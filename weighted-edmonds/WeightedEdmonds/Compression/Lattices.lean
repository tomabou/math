import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import WeightedEdmonds.Compression.Approximation

section
/-
From one nonzero short row to the approximation primitive. The first
entry may have either sign. A zero first entry would force all other
entries to vanish. The returned numerator is rounded again at the
original, unscaled denominator.
-/

namespace WScaling.Compress

variable {n M T K N : ℕ}

def rounded (r : Weight n) (M T : ℕ) : Weight n :=
  fun i => nearest ((T:ℤ)*r i) M

structure Row (a : Weight n) (T : ℕ) where
  q : ℤ
  y : Weight n

namespace Row

variable {a : Weight n}

def err (u : Row a T) (i : Fin n) := u.q*a i - (T:ℤ)*u.y i

def Nonzero (u : Row a T) := u.q ≠ 0 ∨ ∃ i, u.err i ≠ 0

structure Short (K : ℕ) (u : Row a T) : Prop where
  nz : u.Nonzero
  lead : 2*K*u.q.natAbs ≤ T
  tail : ∀ i, 2*K*(u.err i).natAbs ≤ T

theorem Short.first_ne {u : Row a T} (h : u.Short K) (hk : 0 < K) (ht : 0 < T) :
    u.q ≠ 0 := by
  intro hz
  obtain ⟨i,hi⟩ := h.nz.resolve_left (not_ne_iff.mpr hz)
  have hh := h.tail i
  rw [err,hz,zero_mul,zero_sub,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at hh
  have hn : u.y i ≠ 0 := by
    intro hy
    exact hi (by rw [err,hz,hy,zero_mul,mul_zero,sub_zero])
  have h1 := Nat.le_mul_of_pos_right T (show 0 < (u.y i).natAbs by omega)
  have h2 := Nat.mul_le_mul (show 2 ≤ 2*K by omega) h1
  omega

theorem Short.q_le {u : Row a T} (h : u.Short K) (hk : 0 < K) :
    u.q.natAbs ≤ T :=
  (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*K)).trans h.lead

end Row

def Good (r : Weight n) (M K q : ℕ) :=
  ∀ i, K * ((q:ℤ)*r i - (M:ℤ)*nearest ((q:ℤ)*r i) M).natAbs < M

theorem nearest_cert {x y q : ℤ} (hm : 0 < M)
    (h : K * (q*x - (M:ℤ)*y).natAbs < M) :
    K * ((q.natAbs:ℤ)*x - (M:ℤ)*nearest ((q.natAbs:ℤ)*x) M).natAbs < M := by
  by_cases hq : 0 ≤ q
  · rw [show (q.natAbs:ℤ) = q by omega]
    exact (Nat.mul_le_mul_left _ (nearest_min _ y hm)).trans_lt h
  · rw [show (q.natAbs:ℤ) = -q by omega]
    apply (Nat.mul_le_mul_left K (nearest_min _ (-y) hm)).trans_lt
    rw [show -q*x - (M:ℤ)*(-y) = -(q*x - (M:ℤ)*y) by ring,Int.natAbs_neg]
    exact h

theorem Row.Short.good {r : Weight n} {u : Row (rounded r M T) T}
    (h : u.Short K) (hm : 0 < M) (ht : 0 < T) :
    Good r M K u.q.natAbs := fun i =>
  nearest_cert (y := u.y i) hm (scaled_error _ _ _ hm ht h.lead (h.tail i))

def ofShort {r : Weight n} (hr : 0 < norm r) (ht : 0 < T)
    (u : Row (rounded r (norm r) T) T) (h : u.Short (radius N)) : Approx N T r where
  q := u.q.natAbs
  y := fun i => nearest ((u.q.natAbs:ℤ)*r i) (norm r)
  pos := by
    have := h.first_ne (Nat.succ_pos _) ht
    omega
  small := h.q_le (Nat.succ_pos _)
  close := h.good hr ht

end WScaling.Compress

end

section
/-
The integer Gram determinant form of the terminal reduction inequalities.
For a rank n+1 basis D i is the Gram determinant of the first i rows.
The adjacent coefficient e i is the size-reduced integer numerator.
-/

namespace WScaling.Compress

variable {n T : ℕ}

def Row.square {a : Weight n} (u : Row a T) :=
  u.q.natAbs^2 + ∑ i, (u.err i).natAbs^2

theorem Row.positive {a : Weight n} {u : Row a T} (h : 0 < u.square) : u.Nonzero := by
  by_cases hq : u.q = 0
  · right
    by_contra hh
    have hz : ∀ i, u.err i = 0 := fun i => not_ne_iff.mp fun he => hh ⟨i,he⟩
    simp [square,hq,hz] at h
  · exact Or.inl hq

structure Gram (n T : ℕ) where
  D : ℕ → ℕ
  e : ℕ → ℤ
  zero : D 0 = 1
  pos : ∀ i ≤ n+1, 0 < D i
  last : D (n+1) = T^(2*n)
  reduced : ∀ i < n, 2*(e i).natAbs ≤ D (i+1)
  test : ∀ i < n, 3*(D (i+1))^2 ≤ 4 * (D i * D (i+2) + (e i).natAbs^2)

def triangle : ℕ → ℕ
  | 0 => 0
  | i+1 => triangle i + (i+1)

theorem twice_triangle (n : ℕ) : 2 * triangle n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle,Nat.mul_add,ih]
    ring

namespace Gram

variable (g : Gram n T)

theorem neighboring {i : ℕ} (hi : i < n) : (g.D (i+1))^2 ≤ 2 * (g.D i * g.D (i+2)) := by
  have he := Nat.pow_le_pow_left (g.reduced i hi) 2
  rw [Nat.mul_pow] at he
  have ht := g.test i hi
  rw [Nat.mul_add] at ht
  omega

theorem ratio {i : ℕ} (hi : i ≤ n) :
    g.D 1 * g.D i ≤ 2^i * g.D (i+1) := by
  induction i with
  | zero => simp [g.zero]
  | succ i ih =>
    apply Nat.le_of_mul_le_mul_right _ (g.pos i (by omega))
    calc
      _ = (g.D 1 * g.D i) * g.D (i+1) := by ring
      _ ≤ (2^i * g.D (i+1)) * g.D (i+1) :=
        Nat.mul_le_mul_right _ (ih (by omega))
      _ = 2^i * (g.D (i+1))^2 := by ring
      _ ≤ 2^i * (2 * (g.D i * g.D (i+2))) :=
        Nat.mul_le_mul_left _ (g.neighboring hi)
      _ = _ := by rw [Nat.pow_succ]; ring

theorem initial {i : ℕ} (hi : i ≤ n) :
    g.D 1 ^ (i+1) ≤ 2^triangle i * g.D (i+1) := by
  induction i with
  | zero => simp [triangle]
  | succ i ih =>
    calc
      _ = g.D 1 ^ (i+1) * g.D 1 := Nat.pow_succ _ _
      _ ≤ 2^triangle i * g.D (i+1) * g.D 1 :=
        Nat.mul_le_mul_right _ (ih (by omega))
      _ = 2^triangle i * (g.D 1 * g.D (i+1)) := by ring
      _ ≤ 2^triangle i * (2^(i+1)*g.D (i+2)) := Nat.mul_le_mul_left _ (g.ratio hi)
      _ = _ := by rw [triangle,Nat.pow_add 2 (triangle i) (i+1),Nat.mul_assoc]

theorem length : g.D 1 ^ (n+1) ≤ 2^triangle n * T^(2*n) := by
  rw [← g.last]
  exact g.initial le_rfl

end Gram
end WScaling.Compress

end

section
/-
From terminal integer Gram data to a short row. No real square roots,
Euclidean norms or rounded estimates are needed. The height is n+1.
-/

namespace WScaling.Compress

variable {n K : ℕ}

def threshold (n K : ℕ) := (2*K*2^((n+3)/4))^(n+1)

theorem threshold_pos (n : ℕ) (hk : 0 < K) : 0 < threshold n K :=
  Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.pow_pos (by decide)))

theorem triangle_bound (n : ℕ) : triangle n ≤ (n+3)/4 * (2*(n+1)) := by
  have h := Nat.mul_le_mul_right (n+1) (show n ≤ 4*((n+3)/4) by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [twice_triangle]
  exact h.trans_eq (by ring)

theorem threshold_bound (n K : ℕ) :
    ((2*K)^2)^(n+1) * 2^triangle n ≤ (threshold n K)^2 := by
  rw [threshold,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm (n+1) 2,Nat.mul_pow (2*K) (2^((n+3)/4))]
  apply Nat.mul_le_mul_left
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (triangle_bound n)

theorem take_power {a b p : ℕ} (hp : 0 < p) (h : a^p ≤ b^p) : a ≤ b := by
  by_contra! hh
  exact (not_lt.mpr h) (Nat.pow_lt_pow_left hh (ne_of_gt hp))

theorem Gram.entry (g : Gram n (threshold n K)) {x : ℕ} (hx : x^2 ≤ g.D 1) :
    2*K*x ≤ threshold n K := by
  apply take_power (p := 2) (by decide)
  apply take_power (Nat.succ_pos n)
  rw [Nat.mul_pow,Nat.mul_pow]
  calc
    _ ≤ ((2*K)^2)^(n+1) * (2^triangle n * (threshold n K)^(2*n)) :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hx _).trans g.length)
    _ ≤ (threshold n K)^2 * (threshold n K)^(2*n) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (threshold_bound n K)
    _ = _ := by
      rw [← Nat.pow_add,← Nat.pow_mul,show 2+2*n = 2*(n+1) by omega]

theorem Gram.short_row (g : Gram n (threshold n K))
    {a : Weight n} (u : Row a (threshold n K)) (hu : g.D 1 = u.square) : u.Short K := by
  refine ⟨Row.positive (hu ▸ g.pos 1 (Nat.succ_pos _)),g.entry ?_,fun i => g.entry ?_⟩
  · rw [hu]
    exact Nat.le_add_right _ _
  · rw [hu]
    exact (Finset.single_le_sum (f := fun j => (u.err j).natAbs^2)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)

end WScaling.Compress

end

section
/-
A sufficient local contract for the approximation calls. The basis
implementation need only supply one row in the special lattice and
terminal integral Gram data satisfying the stated identities.
-/

namespace WScaling.Compress

variable {n N K T : ℕ}

theorem rounded_bound (r : Weight n) {M : ℕ} (hr : 0 < M) (hd : norm r ≤ M) (T : ℕ) :
    norm (rounded r (M) T) ≤ T := by
  apply norm_le
  intro i
  let x := (T:ℤ)*r i
  let y := nearest x (M)
  have h := Int.natAbs_sub_le x (x-(M:ℤ)*y)
  rw [sub_sub_cancel,Int.natAbs_mul,Int.natAbs_natCast] at h
  have hu : x.natAbs ≤ T * M := by
    unfold x
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ ((le_norm r i).trans hd)
  have hh : (x - (M:ℤ)*y).natAbs < M := by
    have ht := nearest_error x hr
    unfold y
    omega
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := M)
  rw [Nat.mul_succ, Nat.mul_comm (M) T]
  exact h.trans_lt (Nat.add_lt_add_of_le_of_lt hu hh)

theorem rounded_le (r : Weight n) (hr : 0 < norm r) (T : ℕ) :
    norm (rounded r (norm r) T) ≤ T :=
  rounded_bound r hr le_rfl T

def binarySize (n K : ℕ) := (1 + (K.log2+1) + (n+3)/4)*(n+1)

theorem threshold_bits (n K : ℕ) : threshold n K ≤ 2^binarySize n K := by
  rw [threshold,binarySize,Nat.pow_mul,Nat.pow_add 2 (1+_) _,Nat.pow_add 2 1 _,Nat.pow_one]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_log2_self))) _

end WScaling.Compress

end

section
/-
A potential certificate for a sequence of integral LLL updates. The
data represent positive Gram determinants D₀ through Dₙ₊₁. Only Dᵢ
changes after swapping the i-th and (i+1)-st rows. Here the row
indices begin at one. An ordinary size reduction keeps all Dᵢ fixed.
-/

namespace WScaling.Compress

variable {n : ℕ}

structure Positive (n : ℕ) where
  D : ℕ → ℕ
  pos : ∀ i ≤ n+1, 0 < D i

def Positive.value (A : Positive n) :=
  ∏ j ∈ Finset.range (n+1), A.D (j+1)

theorem Positive.nonzero (A : Positive n) : 0 < A.value := by
  apply Finset.prod_pos
  intro j hj
  exact A.pos _ (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

structure Swap (A C : Positive n) (i e : ℕ) : Prop where
  starts : 1 ≤ i
  valid : i ≤ n
  unchanged : ∀ j ≠ i, A.D j = C.D j
  division : A.D i * C.D i = A.D (i-1)*A.D (i+1) + e^2
  failure : 4*(A.D (i-1)*A.D (i+1) + e^2) < 3*(A.D i)^2

theorem Swap.contracts {A C : Positive n} {i e : ℕ} (h : Swap A C i e) :
    4 * C.D i < 3 * A.D i := by
  apply Nat.lt_of_mul_lt_mul_left (a := A.D i)
  rw [Nat.mul_left_comm,Nat.mul_left_comm (A.D i) 3,h.division,← Nat.pow_two]
  exact h.failure

theorem Swap.drop {A C : Positive n} {i e : ℕ} (h : Swap A C i e) :
    4 * C.value ≤ 3 * A.value := by
  have hi := h.starts
  have hj := h.valid
  have hm : i-1 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have hh : (∏ j ∈ (Finset.range (n+1)).erase (i-1), A.D (j+1)) =
      ∏ j ∈ (Finset.range (n+1)).erase (i-1), C.D (j+1) := by
    apply Finset.prod_congr rfl
    intro j hmem
    have hn := (Finset.mem_erase.mp hmem).1
    exact h.unchanged _ (by omega)
  unfold Positive.value
  rw [← Finset.mul_prod_erase _ (fun j => C.D (j+1)) hm,
      ← Finset.mul_prod_erase _ (fun j => A.D (j+1)) hm,hh,
      Nat.sub_add_cancel hi,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h.contracts.le

end WScaling.Compress

end

section
/-
Every finite prefix of a reduction trace admits the same polynomial
iteration bound. Indices i and j are the initial and final cursor.
The last two counters record swaps and total iterations.
-/

namespace WScaling.Compress

variable {n i j e s t b : ℕ} {A C : Positive n}

namespace Trace

theorem halves (h : 3*b ≤ s) : 2^b * 3^s ≤ 4^s := by
  induction b generalizing s with
  | zero => simpa using Nat.pow_le_pow_left (show 3 ≤ 4 by decide) s
  | succ b ih =>
    let m := s-3
    have hm : 3*b ≤ m := by unfold m; omega
    have hs : s = m+3 := by unfold m; omega
    calc
      _ = (2^b*3^m)*(2*3^3) := by rw [hs,Nat.pow_add,Nat.pow_succ];ring
      _ ≤ 4^m * 4^3 := Nat.mul_le_mul (ih hm) (by decide)
      _ = _ := by rw [hs,Nat.pow_add]

end Trace
end WScaling.Compress

end
