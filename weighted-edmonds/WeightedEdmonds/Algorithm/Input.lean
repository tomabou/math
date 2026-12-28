import WeightedEdmonds.Local.Shifts
import WeightedEdmonds.Model.Loops

section
/-
Computing the degree alone. No monomial perturbation, rescore, or
final numerical coefficient extraction is needed. The threshold test
uses just the integral offset of the last nonempty state.
-/

namespace RCost
open WScaling WScaling.Polynomial
variable {n N m : ℕ} {k : Type} [Field k]

/-- The intended Laurent degree, with none standing for minus infinity. -/
def Degree (P : Laurent n k) (z : Option ℤ) : Prop :=
  match z with
  | none => P = 0
  | some a => P a ≠ 0 ∧ ∀ b, a < b → P b = 0

/-- The threshold and offset are both signed integers. -/
def answer (threshold μ : ℤ) : Option ℤ :=
  if threshold < μ then none else some (-μ)

def target (w : Weight n) (m N : ℕ) : Weight (n+m) :=
  fun i => -(guardWeight w m N i)

omit [Field k] in
theorem objective {g : Support n k} {μ : ℤ} {u : Weight n}
    (h : IsMin g (fun i => -u i) μ) :
    Correct g u ⟨-μ,g.filter (fun a => decide (dot u a.key = -μ))⟩ := by
  obtain ⟨hl,a,ha,he⟩ := h
  rw [dot_neg] at he
  refine ⟨?_,?_,rfl⟩
  · intro b hb
    have h' := hl b hb
    rw [dot_neg] at h'
    change _ ≤ -μ
    omega
  · intro hnil
    exact List.filter_eq_nil_iff.mp hnil a ha (decide_eq_true (by omega))

theorem degree_project {P : Poly (n+m) k} {w : Weight n} {μ : ℤ}
    (ht : P.totalDegree ≤ N) (hm : IsMin (terms P) (target w m N) μ) :
    Degree (weight w (project m P)) (answer (barrier w N) μ) := by
  have hh := objective (u := guardWeight w m N) hm
  have h0 := (guard_threshold (terms_total ht) hh).trans (restrict_terms_nil P)
  change -μ < -barrier w N ↔ project m P = 0 at h0
  rw [answer]
  split
  next he =>
    exact (weight_nil _ _).mpr (h0.mp (by omega))
  next he =>
    have hr := guard_restore (terms_total ht) hh (by
      change -barrier w N ≤ -μ
      omega)
    obtain ⟨a,ha,ha'⟩ := hr.witness
    have ha₀ := (restrict_terms_mem P a).mp ha
    have hw : Optimal (terms (project m P)) w ⟨-μ,a⟩ := by
      refine ⟨ha₀,(terms_reduced _).2 _ ha₀,ha',?_⟩
      exact fun b hb => hr.1 b ((restrict_terms_mem P b).mpr hb)
    have htop := (attains_of_optimal hw).highest
    exact ⟨htop.2.1,htop.1⟩

theorem degree {C : Square N k} {A : Fin n → Square N k}
    {w : Weight n} {μ : ℤ}
    (hm : IsMin (terms (pencil C (augment A)).det) (target w (N*N) N) μ) :
    Degree (weightedPencil C A w).det (answer (barrier w N) μ) := by
  have he := degree_project (pencil_total _ _) hm
  rw [show project (N*N) (pencil C (augment A)).det = (pencil C A).det from
    project_pencil_det C A _,weight_pencil_det] at he
  exact he

end RCost

end

section
/-
Signed bits by comparison to an integral power of two, from most
significant to least significant. No bit extraction operation and no
integer division occur in the schedule.
-/

namespace RCost
open WScaling

variable {n m N h : ℕ} {w : Weight n}

def narrow (h : ℕ) (u : Weight n) := ∀ i, (u i).natAbs < 2^h

def rounds (N h : ℕ) := h+N+2

/-- A single auxiliary-label penalty can be formed by additions and
multiplication. This identity removes the double negation. -/
theorem target_cases (w : Weight n) (m N : ℕ) :
    target w m N = Fin.addCases (motive := fun _ => ℤ) (fun i => -w i)
      (fun _ => 2*barrier w N + 1) := by
  funext i
  cases i using Fin.addCases <;> simp [target,guardWeight,extendBy]
  omega

theorem narrow_norm (hw : narrow h w) : norm w < 2^h := by
  have he : 0 < 2^h := Nat.pow_pos (by decide)
  have hb : norm w ≤ 2^h-1 := norm_le _ (fun i => by have := hw i; omega)
  omega

theorem guard_small (N : ℕ) (hw : narrow h w) :
    2*(N*norm w)+1 < 2^(rounds N h) := by
  have hw' : norm w + 1 ≤ 2^h := narrow_norm hw
  have hs : N+1 ≤ 2^N := Nat.lt_two_pow_self
  have he := Nat.mul_le_mul hw' hs
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm (norm w) N] at he
  rw [rounds,Nat.pow_add,Nat.pow_add]
  omega

theorem target_small (m N : ℕ) (hw : narrow h w) :
    narrow (rounds N h) (target w m N) := by
  rw [target_cases]
  intro i
  cases i using Fin.addCases with
  | left j =>
    rw [Fin.addCases_left,Int.natAbs_neg]
    exact (hw j).trans_le (Nat.pow_le_pow_right (by decide) (by unfold rounds; omega))
  | right j =>
    rw [Fin.addCases_right]
    have he : 2 * barrier w N + 1 = ((2*(N*norm w)+1 : ℕ) : ℤ) := by
      simp [barrier]
    rw [he,Int.natAbs_natCast]
    exact guard_small N hw

def place (h : ℕ) : ℤ := 2^h

def bit (p x : ℤ) : ℤ := if p ≤ x then 1 else if x ≤ -p then -1 else 0

def tail (p x : ℤ) : ℤ := x-p*bit p x

def bits (h : ℕ) (w : Weight n) : Weight n := fun i => bit (place h) (w i)
def next (h : ℕ) (w : Weight n) : Weight n := fun i => tail (place h) (w i)

theorem bit_bound (p x : ℤ) : -1 ≤ bit p x ∧ bit p x ≤ 1 := by
  unfold bit
  split_ifs <;> omega

theorem bit_exact (p x : ℤ) : digit (bit p x) = bit p x := by
  unfold bit
  split_ifs <;> decide

theorem place_eq (h : ℕ) : place h = ((2^h : ℕ) : ℤ) := by simp [place]

theorem next_small (hw : narrow (h+1) w) : narrow h (next h w) := by
  intro i
  have hi := hw i
  rw [Nat.pow_succ] at hi
  have he : 0 < 2^h := Nat.pow_pos (by decide)
  unfold next tail bit
  rw [place_eq]
  split_ifs <;> simp only [Int.mul_one,Int.mul_neg,Int.mul_zero] <;> omega

def combine (h : ℕ) (u v : Weight n) : Weight n :=
  fun i => place h * u i + v i

def advance (h : ℕ) (u v : Weight n) : Weight n :=
  fun i => 2*u i + bits h v i

theorem combine_step (h : ℕ) (u v : Weight n) :
    combine h (advance h u v) (next h v) = combine (h+1) u v := by
  funext i
  simp only [combine,advance,bits,next,tail,place,pow_succ]
  ring

theorem combine_zero (u : Weight n) (hw : narrow 0 w) : combine 0 u w = u := by
  funext i
  have he := hw i
  rw [pow_zero] at he
  simp only [combine,place,pow_zero,one_mul]
  omega

theorem combine_start (h : ℕ) (w : Weight n) : combine h (fun _ => 0) w = w := by
  funext i
  simp [combine]

end RCost

end

/-
Laurent degrees are unchanged by extension of the coefficient field.
There is no need to compute a partial inverse to the field embedding.
-/

noncomputable section
namespace RCost
open WScaling WScaling.Polynomial MvPolynomial

variable {K k : Type} [Field K] [Field k] {n m : ℕ}

theorem weight_zero (φ : K →+* k) (w : Weight n) (P : Poly n K) (j : ℤ) :
    weight w (MvPolynomial.map φ P) j = 0 ↔ weight w P j = 0 := by
  rw [MvPolynomial.eq_zero_iff,MvPolynomial.eq_zero_iff]
  apply forall_congr'
  intro a
  rw [weight_coeff,weight_coeff,coeff_map]
  split
  · exact map_eq_zero_iff φ φ.injective
  · simp

theorem degree_map (φ : K →+* k) (w : Weight n) (P : Poly n K) (z : Option ℤ) :
    Degree (weight w (MvPolynomial.map φ P)) z ↔ Degree (weight w P) z := by
  cases z with
  | none =>
    rw [Degree,Degree,weight_nil,weight_nil]
    exact map_eq_zero_iff (MvPolynomial.map φ) (MvPolynomial.map_injective φ φ.injective)
  | some j =>
    simp only [Degree,ne_eq,weight_zero φ]

theorem determinant_map (φ : K →+* k) (w : Weight n)
    (C : Square m K) (A : Fin n → Square m K) (z : Option ℤ) :
    Degree (weightedPencil (C.map φ) (fun i => (A i).map φ) w).det z ↔
      Degree (weightedPencil C A w).det z := by
  rw [← weight_pencil_det,← weight_pencil_det,← WSlope.Param.mapped_pencil,degree_map]

theorem degree_unique {P : Laurent n K} {z z' : Option ℤ}
    (h : Degree P z) (h' : Degree P z') : z = z' := by
  cases z <;> cases z'
  · rfl
  · simp only [Degree] at h h'
    exact False.elim (h'.1 (by rw [h]; rfl))
  · simp only [Degree] at h h'
    exact False.elim (h.1 (by rw [h']; rfl))
  · simp only [Degree] at h h'
    exact congrArg some (le_antisymm
      (not_lt.mp (fun hl => h.1 (h'.2 _ hl)))
      (not_lt.mp (fun hl => h'.1 (h.2 _ hl))))

end RCost

end

/-
Canonical physical input. The matrix order is m, the number of
ordinary labels is n. The weight header has the length of the largest
unsigned magnitude, counting one bit even when all weights are zero.
The rank promise is part of the input domain only.
-/

noncomputable section
namespace RCost
open Cost (Val nb ib)
open Cost (nb_le nb_of_le lt_two_nb)
open WScaling WScaling.Polynomial

structure Raw (d : ℕ) (K : Type) [Field K] where
  n : ℕ
  m : ℕ
  C : Square m K
  A : Fin n → Square m K
  w : Weight n
  rk : ∀ i, (A i).rank ≤ d

namespace Raw

variable {K : Type} [Field K] {d m : ℕ}

def matrix (C : Square m K) : Val K :=
  .vec m (fun i => .vec m (fun j => .fld (C i j)))

def span (H : K → ℕ) (C : Square m K) :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => H (C i j)

omit [Field K] in
theorem span_ge (H : K → ℕ) (C : Square m K) (i j : Fin m) :
    H (C i j) ≤ span H C :=
  le_trans (Finset.le_sup (f := fun j => H (C i j)) (Finset.mem_univ j))
    (Finset.le_sup (f := fun i => Finset.univ.sup fun j => H (C i j)) (Finset.mem_univ i))

omit [Field K] in
theorem matrix_height (H : K → ℕ) (C : Square m K) :
    (matrix C).height H ≤ max (nb m) (span H C) := by
  apply max_le (le_max_left ..)
  exact Finset.sup_le fun i _ =>
    max_le (le_max_left ..) (Finset.sup_le fun j _ => (span_ge H C i j).trans (le_max_right ..))

variable (x : Raw d K)

def header := nb (norm x.w)
def size := x.n+x.m+x.header
def peak (H : K → ℕ) := max (span H x.C) (Finset.univ.sup fun i => span H (x.A i))
def bits (H : K → ℕ) := x.size+x.peak H

def encode : Val K :=
  .pair (.nat x.n) (.pair (.nat x.m) (.pair (.nat x.header)
    (.pair (.vec x.n fun i => .int (x.w i)) (.pair (matrix x.C) (.vec x.n fun i => matrix (x.A i))))))

theorem bound : narrow x.header x.w :=
  fun i => (le_norm x.w i).trans_lt (lt_two_nb _)

theorem C_le (H : K → ℕ) (i j : Fin x.m) : H (x.C i j) ≤ x.peak H :=
  (span_ge H x.C i j).trans (le_max_left ..)

theorem A_le (H : K → ℕ) (l : Fin x.n) (i j : Fin x.m) : H (x.A l i j) ≤ x.peak H :=
  (span_ge H (x.A l) i j).trans
    ((Finset.le_sup (f := fun l => span H (x.A l)) (Finset.mem_univ l)).trans (le_max_right ..))

theorem encode_height (H : K → ℕ) : x.encode.height H ≤ x.bits H + 2 := by
  have hn : nb x.n ≤ x.bits H + 2 := (nb_le _).trans (by unfold bits size; omega)
  have hm : nb x.m ≤ x.bits H + 2 := (nb_le _).trans (by unfold bits size; omega)
  have hh : nb x.header ≤ x.bits H + 2 := (nb_le _).trans (by unfold bits size; omega)
  refine max_le hn (max_le hm (max_le hh (max_le (max_le hn ?_)
    (max_le ((matrix_height _ _).trans (max_le hm ?_))
      (max_le hn (Finset.sup_le fun i _ => (matrix_height _ _).trans (max_le hm ?_)))))))
  · apply Finset.sup_le
    intro i _
    change ib (x.w i) ≤ _
    exact (Nat.succ_le_succ (nb_of_le (x.bound i).le)).trans (by unfold bits size; omega)
  · exact (le_max_left _ _).trans (show x.peak H ≤ _ by unfold bits; omega)
  · exact (Finset.le_sup (f := fun l => span H (x.A l)) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans (show x.peak H ≤ _ by unfold bits; omega))

theorem bits_eq {H : K → ℕ} (h : ∀ a, H a = 0) : x.bits H = x.size := by
  simp [bits,peak,span,h]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => le_rfl)

theorem rank_lift {k : Type} [Field k] (φ : K →+* k) (x : Raw d K) (i : Fin x.n) :
    ((x.A i).map φ).rank ≤ d := WSlope.Param.mapped_rank φ _ (x.rk i)

end Raw
end RCost

end

/-
Inert labels allow every numerical search to operate in the range
where full-size blocks exist. Padding does not alter any attained
weight or the identically-zero case.
-/

noncomputable section
namespace RCost.Padding
open Cost WScaling WScaling.Polynomial MvPolynomial

variable {k : Type} [Field k] {n m : ℕ}

def pad (b : ℕ) {V : Type} [Zero V] (f : Fin n → V) (i : Fin (n+b)) :=
  if h : i.val < n then f ⟨i.val,h⟩ else 0

theorem pad_left (b : ℕ) {V : Type} [Zero V] (f : Fin n → V) (i : Fin n) :
    pad b f (Fin.castAdd b i) = f i := by
  simp [pad]

theorem pad_right (b : ℕ) {V : Type} [Zero V] (f : Fin n → V) (i : Fin b) :
    pad b f (Fin.natAdd n i) = 0 := by
  simp [pad]

def carry (b : ℕ) : Laurent n k →+* Laurent (n+b) k :=
  AddMonoidAlgebra.mapRangeRingHom ℤ (rename (Fin.castAdd b)).toRingHom

theorem carry_zero (b : ℕ) (P : Laurent n k) (j : ℤ) :
    carry b P j = 0 ↔ P j = 0 := by
  change rename (Fin.castAdd b) (P j) = 0 ↔ P j = 0
  exact map_eq_zero_iff _ (rename_injective _ (Fin.castAdd_injective ..))

theorem carry_degree (b : ℕ) (P : Laurent n k) (z : Option ℤ) :
    Degree (carry b P) z ↔ Degree P z := by
  cases z with
  | none =>
    rw [Degree,Degree]
    refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
    exact AddMonoidAlgebra.ext fun j => (carry_zero _ _ _).mp (by rw [h]; rfl)
  | some j => simp only [Degree, ne_eq, carry_zero]

theorem carry_pencil (b : ℕ) (C : Square m k) (A : Fin n → Square m k) (w : Weight n) :
    carry b (weightedPencil C A w).det =
      (weightedPencil C (pad b A) (pad b w)).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  simp only [weightedPencil,Matrix.of_apply,carry]
  rw [Fin.sum_univ_add]
  simp [-LaurentPolynomial.single_eq_C_mul_T,pad_left,pad_right]

theorem degree (b : ℕ) (C : Square m k) (A : Fin n → Square m k) (w : Weight n)
    (z : Option ℤ) :
    Degree (weightedPencil C (pad b A) (pad b w)).det z ↔
      Degree (weightedPencil C A w).det z := by
  rw [← carry_pencil,carry_degree]

theorem rank (b : ℕ) {d : ℕ} {A : Fin n → Square m k} (hr : ∀ i, (A i).rank ≤ d)
    (i : Fin (n+b)) : (pad b A i).rank ≤ d := by
  unfold pad
  split
  · exact hr _
  · simp

theorem narrow (b : ℕ) {h : ℕ} {w : Weight n} (hw : RCost.narrow h w) :
    RCost.narrow h (pad b w) := by
  intro i
  unfold pad
  split
  · exact hw _
  · simp

end RCost.Padding

end
