import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import WeightedEdmonds.Scaling.Polynomials

section
/-
Simultaneous approximation for sign compression. The integer residual
q r - M y is supported on strictly fewer coordinates than r. Every
coordinate of maximal size vanishes at once. The approximation primitive
will later be supplied by a finite pigeonhole proof or taken as input.
-/

namespace WScaling.Compress

variable {n N B : ℕ} {r : Weight n}

def radius (N : ℕ) : ℕ := 2*N+1

def active (r : Weight n) := Finset.univ.filter (fun i => r i ≠ 0)

theorem active_card (r : Weight n) : (active r).card ≤ n := by
  simpa using Finset.card_le_univ (active r)

theorem mem_active (r : Weight n) (i : Fin n) : i ∈ active r ↔ r i ≠ 0 := by
  simp [active]

theorem attains (hr : 0 < norm r) : ∃ i, (r i).natAbs = norm r := by
  by_contra hn
  have h : norm r ≤ norm r - 1 := by
    apply norm_le
    intro i
    have h1 : (r i).natAbs ≠ norm r := fun he => hn ⟨i,he⟩
    have h2 := le_norm r i
    omega
  omega

structure Approx (N B : ℕ) (r : Weight n) where
  q : ℕ
  y : Weight n
  pos : 0 < q
  small : q ≤ B
  close : ∀ i, radius N * ((q:ℤ)*r i - (norm r:ℤ)*y i).natAbs < norm r

namespace Approx

variable (a : Approx N B r)

def residual : Weight n := fun i => (a.q:ℤ)*r i - (norm r:ℤ)*a.y i

theorem reduced (i : Fin n) : (a.residual i).natAbs < norm r :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos (2*N))).trans_lt (a.close i)

theorem smaller (hr : 0 < norm r) : radius N * norm a.residual < norm r := by
  by_cases hz : norm a.residual = 0
  · rwa [hz,Nat.mul_zero]
  obtain ⟨i,hi⟩ := attains (Nat.pos_of_ne_zero hz)
  rw [← hi]
  exact a.close i

theorem amount (i : Fin n) : (a.y i).natAbs ≤ a.q := by
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := norm r)
  have h : (norm r : ℤ)*a.y i = (a.q:ℤ)*r i - a.residual i := by
    simp [residual]
  have hu := Int.natAbs_sub_le ((a.q:ℤ)*r i) (a.residual i)
  rw [← h,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hu
  rw [Nat.mul_succ]
  exact hu.trans_lt (Nat.add_lt_add_of_le_of_lt
    ((Nat.mul_le_mul_left a.q (le_norm r i)).trans_eq (Nat.mul_comm _ _)) (a.reduced i))

theorem bounded : norm a.y ≤ B :=
  norm_le _ fun i => (a.amount i).trans a.small

theorem destroy (i : Fin n) (h : ∃ t : ℤ, r i = (norm r:ℤ)*t) : a.residual i = 0 := by
  obtain ⟨t,ht⟩ := h
  have hs := a.reduced i
  have he : a.residual i = (norm r:ℤ)*((a.q:ℤ)*t-a.y i) := by
    rw [residual,ht]
    ring
  rw [he,Int.natAbs_mul,Int.natAbs_natCast] at hs
  have hz : (a.q:ℤ)*t-a.y i = 0 := by
    by_contra hn
    exact (not_le.mpr hs) (Nat.le_mul_of_pos_right _ (by omega))
  rw [he,hz,mul_zero]

theorem drops (hr : 0 < norm r) : (active a.residual).card < (active r).card := by
  apply Finset.card_lt_card
  constructor
  · intro i hi
    rw [mem_active]
    rw [mem_active] at hi
    exact fun hz => hi (a.destroy i ⟨0,by rw [mul_zero,hz]⟩)
  · intro hs
    obtain ⟨i,hi⟩ := attains hr
    have h : i ∈ active r := (mem_active _ _).mpr (by omega)
    apply (mem_active _ _).mp (hs h)
    apply a.destroy i
    by_cases hp : 0 ≤ r i
    · exact ⟨1,by rw [mul_one];omega⟩
    · exact ⟨-1,by rw [mul_neg_one];omega⟩

end Approx
end WScaling.Compress

end

section
/-
The same two algebraic facts prove the simultaneous-approximation
sign rule and the integer lexicographic combination rule.
-/

namespace WScaling.Compress

variable {n N B : ℕ} {r : Weight n}

theorem signed_linear (a b : ℤ) (u v z : Weight n) :
    signed (fun i => a*u i + b*v i) z = a*signed u z + b*signed v z := by
  unfold signed
  generalize List.finRange n = entries
  induction entries with
  | nil => simp [signedAt]
  | cons i rest ih =>
    simp only [signedAt,ih]
    ring

theorem signed_bound (w z : Weight n) :
    0 ≤ l1 z ∧ ((signed w z).natAbs:ℤ) ≤ (norm w:ℤ)*l1 z := by
  unfold signed l1
  generalize List.finRange n = entries
  induction entries with
  | nil => simp [signedAt,l1At]
  | cons i rest ih =>
    rw [l1At,signedAt,mul_add]
    refine ⟨by omega,?_⟩
    have h := Int.ofNat_le.mpr (Int.natAbs_add_le (w i * z i) (signedAt w z rest))
    rw [Int.natAbs_mul,Int.natCast_add,Int.natCast_mul] at h
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (le_norm w i)) (Int.natCast_nonneg _))
      ih.2)

theorem short_bound (w z : Weight n) (hz : l1 z < 2*(N:ℤ)+1) :
    (signed w z).natAbs ≤ 2*N * norm w := by
  have h := (signed_bound w z).2.trans
    (mul_le_mul_of_nonneg_left (show l1 z ≤ 2*(N:ℤ) by omega) (Int.natCast_nonneg _))
  rw [mul_comm] at h
  apply Int.ofNat_le.mp
  simpa using h

theorem lex {m : ℕ} {a b : ℤ} (h : b.natAbs < m) :
    (m:ℤ)*a + b < 0 ↔ a < 0 ∨ a = 0 ∧ b < 0 := by
  rcases lt_trichotomy a 0 with hn|hz|hp
  · have h' := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) (Int.natCast_nonneg m)
    rw [mul_neg_one] at h'
    omega
  · rw [hz,mul_zero]
    omega
  · have h' := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) (Int.natCast_nonneg m)
    rw [mul_one] at h'
    omega

theorem Approx.lex_rule (a : Approx N B r) (hr : 0 < norm r)
    (z : Weight n) (hz : l1 z < 2*(N:ℤ)+1) :
    signed r z < 0 ↔ signed a.y z < 0 ∨
      signed a.y z = 0 ∧ signed a.residual z < 0 := by
  have ht : (signed a.residual z).natAbs < norm r :=
    (short_bound _ _ hz).trans_lt ((Nat.mul_le_mul_right _ (Nat.le_succ (2*N))).trans_lt
      (a.smaller hr))
  have he : (a.q:ℤ)*signed r z = (norm r:ℤ)*signed a.y z + signed a.residual z := by
    have hu := signed_linear (a.q:ℤ) (-(norm r:ℤ)) r a.y z
    simp only [neg_mul,← sub_eq_add_neg] at hu
    change signed a.residual z = _ at hu
    rw [hu]
    ring
  have hq : (0:ℤ) < a.q := by have := a.pos; omega
  rw [← mul_lt_mul_iff_right₀ hq,mul_zero,he]
  exact lex ht

end WScaling.Compress

end

section
/-
A pair of adjacent stages is replaced by one integer weight.
The lower-priority vector determines the multiplier, and a separate
base controls the length of the final integer representation.
-/

namespace WScaling.Compress

variable {n N B T : ℕ} {r x : Weight n}

def factor (N : ℕ) (x : Weight n) := 2*N * norm x + 1

def combine (N : ℕ) (y x : Weight n) : Weight n :=
  fun i => (factor N x : ℤ)*y i + x i

def radix (N B : ℕ) := radius N * B + 1

end WScaling.Compress

end

section
/-
Explicit bit bounds. Here b may be any advertised bound such that
the primitive always returns a denominator at most 2^b.
-/

namespace WScaling.Compress

variable {n N B b : ℕ}

theorem radius_bits (N : ℕ) : (radius N).log2 ≤ N+1 := by
  induction N with
  | zero => decide
  | succ N ih =>
    have hp : radius N.succ < 2^(N+1+1+1) := by
      have hj : radius N < 2^(N+1+1) :=
        (Nat.log2_lt (Nat.succ_ne_zero _)).mp (Nat.lt_succ_of_le ih)
      rw [Nat.pow_succ]
      suffices ∀ z, radius N < z → radius N.succ < z*2 from this _ hj
      intro z hz
      unfold radius at hz ⊢
      omega
    exact Nat.le_of_lt_succ ((Nat.log2_lt (Nat.succ_ne_zero _)).mpr hp)

end WScaling.Compress

end

section
/-
Nearest integer rounding, with upward ties, and the basic error
estimate for a row in the integer lattice. This uses the exact
denominator T of the rounded input, not a floating-point model.
-/

namespace WScaling.Compress

variable {M T K : ℕ}

def nearest (x : ℤ) (M : ℕ) := (2*x + M)/(2*M)

theorem nearest_error (x : ℤ) (hm : 0 < M) :
    2 * (x - (M:ℤ)*nearest x M).natAbs ≤ M := by
  have hp : (0:ℤ) < 2*M := by omega
  have hlo := Int.emod_nonneg (2*x+M) hp.ne'
  have hhi := Int.emod_lt_of_pos (2*x+M) hp
  have he := Int.mul_ediv_add_emod (2*x+M) (2*M)
  rw [mul_assoc] at he
  unfold nearest
  omega

theorem nearest_min (x y : ℤ) (hm : 0 < M) :
    (x - (M:ℤ)*nearest x M).natAbs ≤ (x - (M:ℤ)*y).natAbs := by
  by_cases he : y = nearest x M
  · rw [he]
  have h := Int.natAbs_sub_le (x - (M:ℤ)*nearest x M) (x - (M:ℤ)*y)
  rw [show x - (M:ℤ)*nearest x M - (x - (M:ℤ)*y) =
    (M:ℤ)*(y-nearest x M) by ring,Int.natAbs_mul,Int.natAbs_natCast] at h
  have ht := Nat.le_mul_of_pos_right M
    (show 0 < (y-nearest x M).natAbs by omega)
  have hn := nearest_error x hm
  omega

theorem scaled_error (x y q : ℤ) (hm : 0 < M) (ht : 0 < T)
    (hq : 2*K*q.natAbs ≤ T)
    (he : 2*K*(q*nearest ((T:ℤ)*x) M - (T:ℤ)*y).natAbs ≤ T) :
    K * (q*x - (M:ℤ)*y).natAbs < M := by
  let a := nearest ((T:ℤ)*x) M
  have h1 := nearest_error ((T:ℤ)*x) hm
  have h2 : T * (q*x - (M:ℤ)*y).natAbs ≤
      q.natAbs * ((T:ℤ)*x - (M:ℤ)*a).natAbs +
      M * (q*a - (T:ℤ)*y).natAbs := by
    have h := Int.natAbs_add_le (q * ((T:ℤ)*x - (M:ℤ)*a)) ((M:ℤ)*(q*a - (T:ℤ)*y))
    rw [show q * ((T:ℤ)*x - (M:ℤ)*a) + (M:ℤ)*(q*a - (T:ℤ)*y) =
      (T:ℤ)*(q*x - (M:ℤ)*y) by ring] at h
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h
  have h3 : 4*T*(K * (q*x - (M:ℤ)*y).natAbs) ≤ T*M + 2*M*T := by
    calc
      _ = 4*K * (T*(q*x - (M:ℤ)*y).natAbs) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ h2).trans (by
        rw [Nat.mul_add]
        apply Nat.add_le_add
        · rw [show 4*K*(q.natAbs * ((T:ℤ)*x - (M:ℤ)*a).natAbs) =
            2*K*q.natAbs * (2*((T:ℤ)*x - (M:ℤ)*a).natAbs) by ring]
          exact Nat.mul_le_mul hq h1
        · rw [show 4*K*(M * (q*a - (T:ℤ)*y).natAbs) =
            2*M*(2*K*(q*a - (T:ℤ)*y).natAbs) by ring]
          exact Nat.mul_le_mul_left _ he)
  apply Nat.lt_of_mul_lt_mul_left (a := 4*T)
  apply h3.trans_lt
  rw [show T*M + 2*M*T = 3*(T*M) by ring,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos ht hm)

end WScaling.Compress

end
