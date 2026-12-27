import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rectangular elimination with an embedded inverse

The state has fixed shape even as its pivot count grows. After `k` pivots,
`G` is zero outside a chosen `k × k` minor (transposed) and its restriction
there is the inverse of that minor. The lists of pivot positions and the
minor inverse are used only in the invariant, including the size analysis.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.LA
open Matrix

variable {m n F : Type} [Field F] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n] {d : ℕ}

abbrev State (m n F : Type) (d : ℕ) :=
  ℕ × Matrix n m F × Matrix m (Fin d) F × Matrix (Fin d) n F

abbrev State.k (s : State m n F d) := s.1
abbrev State.G (s : State m n F d) := s.2.1
abbrev State.U (s : State m n F d) := s.2.2.1
abbrev State.V (s : State m n F d) := s.2.2.2

def initial (m n F : Type) [Field F] (d : ℕ) : State m n F d :=
  (0, 0, 0, 0)

def residual (M : Matrix m n F) (G : Matrix n m F) : Matrix m n F :=
  M - M * G * M

def corrector (M : Matrix m n F) (G : Matrix n m F) (i : m) (j : n) : Matrix n m F :=
  let D := (1 : Matrix n n F) - G * M
  let E := (1 : Matrix m m F) - M * G
  let p := residual M G i j
  of fun b a => G b a + D b j * p⁻¹ * E i a

def step (M : Matrix m n F) (s : State m n F d) (i : m) (j : n) : State m n F d :=
  let R := residual M s.G
  (s.k + 1, corrector M s.G i j,
    of fun a q => if q.val = s.k then R a j else s.U a q,
    of fun q b => if q.val = s.k then (R i j)⁻¹ * R i b else s.V q b)

section Calculation
variable (M : Matrix m n F) (G : Matrix n m F) (i : m) (j : n)

omit [DecidableEq n] in
theorem left_res : ((1 : Matrix m m F) - M * G) * M = residual M G := by
  rw [Matrix.sub_mul, Matrix.one_mul, residual]

omit [DecidableEq m] in
theorem right_res : M * ((1 : Matrix n n F) - G * M) = residual M G := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, residual]

theorem corrector_mul (b z : n) :
    (corrector M G i j * M) b z =
      (G * M) b z + ((1 : Matrix n n F) - G * M) b j * (residual M G i j)⁻¹ * residual M G i z := by
  let c := ((1 : Matrix n n F) - G * M) b j * (residual M G i j)⁻¹
  calc
    _ = (G * M) b z + c * (((1 : Matrix m m F) - M * G) * M) i z := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      simp only [corrector, of_apply, add_mul, mul_assoc, c]
    _ = _ := by rw [left_res]

theorem mul_corrector (w a : m) :
    (M * corrector M G i j) w a = (M * G) w a +
      residual M G w j * (residual M G i j)⁻¹ * ((1 : Matrix m m F) - M * G) i a := by
  calc
    _ = (M * G) w a + (M * ((1 : Matrix n n F) - G * M)) w j * (residual M G i j)⁻¹ * ((1 : Matrix m m F) - M * G) i a := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      simp only [corrector, of_apply, mul_add, mul_assoc]
    _ = _ := by rw [right_res]

theorem mul_corrector_mul (w : m) (z : n) :
    (M * corrector M G i j * M) w z = (M * G * M) w z +
      residual M G w j * (residual M G i j)⁻¹ * residual M G i z := by
  calc
    _ = (M * G * M) w z + residual M G w j * (residual M G i j)⁻¹ *
        (((1 : Matrix m m F) - M * G) * M) i z := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      simp only [mul_corrector, add_mul, mul_assoc]
    _ = _ := by rw [left_res]

end Calculation

variable {k : ℕ}

/-- Witness for the selected invertible minor. On selected columns
and rows the two projections are the identity. -/
structure Selected (M : Matrix m n F) (G : Matrix n m F) (I : Fin k → m) (J : Fin k → n) : Prop where
  rowInj : Function.Injective I
  colInj : Function.Injective J
  supportRow : ∀ b a, a ∉ Set.range I → G b a = 0
  supportCol : ∀ b a, b ∉ Set.range J → G b a = 0
  projRow : ∀ t a, (M * G) (I t) a = (1 : Matrix m m F) (I t) a
  projCol : ∀ b t, (G * M) b (J t) = (1 : Matrix n n F) b (J t)

/-- `U,V` also record a decomposition whenever there is room for it. -/
structure Good (M : Matrix m n F) (s : State m n F d) : Prop where
  sel : ∃ (I : Fin s.k → m) (J : Fin s.k → n), Selected M s.G I J
  factors : s.k ≤ d → s.U * s.V = M * s.G * M
  blank : ∀ a q, s.k ≤ q.val → s.U a q = 0

theorem good_initial (M : Matrix m n F) (d : ℕ) : Good M (initial m n F d) := by
  refine ⟨⟨Fin.elim0, Fin.elim0, ?_⟩, ?_, ?_⟩
  · exact ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun t => Fin.elim0 t, fun _ t => Fin.elim0 t⟩
  · change 0 ≤ d → (0 : Matrix m (Fin d) F) * 0 = M * 0 * M
    simp
  · exact fun _ _ _ => rfl

namespace Selected

variable {M : Matrix m n F} {G : Matrix n m F} {I : Fin k → m} {J : Fin k → n}
    (h : Selected M G I J)
include h

theorem res_row (t : Fin k) (b : n) : residual M G (I t) b = 0 := by
  rw [residual, sub_apply, sub_eq_zero]
  conv_lhs => rw [← Matrix.one_mul M]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [h.projRow]

theorem res_col (a : m) (t : Fin k) : residual M G a (J t) = 0 := by
  rw [residual, sub_apply, sub_eq_zero, Matrix.mul_assoc]
  conv_lhs => rw [← Matrix.mul_one M]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [h.projCol]

theorem new_row {i : m} {j : n} (p : residual M G i j ≠ 0) : i ∉ Set.range I := by
  rintro ⟨t,rfl⟩
  exact p (h.res_row _ _)

theorem new_col {i : m} {j : n} (p : residual M G i j ≠ 0) : j ∉ Set.range J := by
  rintro ⟨t,rfl⟩
  exact p (h.res_col _ _)

theorem advance {i : m} {j : n} (p : residual M G i j ≠ 0) :
    Selected M (corrector M G i j) (Fin.cons i I) (Fin.cons j J) := by
  refine ⟨Fin.cons_injective_of_injective (h.new_row p) h.rowInj,
    Fin.cons_injective_of_injective (h.new_col p) h.colInj, ?_, ?_, ?_, ?_⟩
  · intro b a ha
    rw [Fin.range_cons, Set.mem_insert_iff, not_or] at ha
    have zero : (M * G) i a = 0 := by simp [Matrix.mul_apply, fun c => h.supportRow c a ha.2]
    simp [corrector, h.supportRow b a ha.2, one_apply, Ne.symm ha.1, zero]
  · intro b a hb
    rw [Fin.range_cons, Set.mem_insert_iff, not_or] at hb
    have zero : (G * M) b j = 0 := by simp [Matrix.mul_apply, fun c => h.supportCol b c hb.2]
    simp [corrector, h.supportCol b a hb.2, one_apply, hb.1, zero]
  · intro t a
    cases t using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, mul_corrector, mul_inv_cancel₀ p, one_mul, sub_apply, add_comm, sub_add_cancel]
    | succ t =>
      rw [Fin.cons_succ, mul_corrector, h.res_row, zero_mul, zero_mul, add_zero, h.projRow]
  · intro b t
    cases t using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, corrector_mul, mul_assoc, inv_mul_cancel₀ p, mul_one, sub_apply,
        add_comm, sub_add_cancel]
    | succ t =>
      rw [Fin.cons_succ, corrector_mul, h.res_col, mul_zero, add_zero, h.projCol]

/-- Restricting the computed matrix to the pivot positions gives a left inverse. -/
theorem minor_mul : G.submatrix J I * M.submatrix I J = 1 := by
  ext t u
  calc
    _ = (G * M) (J t) (J u) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Fintype.sum_of_injective I h.rowInj _ _
        (fun a off => by rw [h.supportRow _ _ off, zero_mul]) (fun _ => rfl)
    _ = _ := by simp only [h.projCol, one_apply, h.colInj.eq_iff]

theorem minor_inverse : G.submatrix J I = (M.submatrix I J)⁻¹ :=
  (Matrix.inv_eq_left_inv h.minor_mul).symm

theorem lower : k ≤ M.rank := by
  let L := G.submatrix J id
  let E := (1 : Matrix n n F).submatrix (Equiv.refl n) J
  have identity : L * M * E = 1 := by
    unfold E
    rw [mul_submatrix_one]
    ext t u
    change (G * M) (J t) (J u) = _
    simp only [h.projCol, one_apply, h.colInj.eq_iff]
  have le := (rank_mul_le_left (L * M) E).trans (rank_mul_le_right L M)
  rwa [identity, rank_one, Fintype.card_fin] at le

theorem upper (z : M * G * M = M) : M.rank ≤ k := by
  have span : M.submatrix id J * G.submatrix J id = M * G := by
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_of_injective J h.colInj _ _
      (fun c off => by rw [h.supportCol _ _ off, mul_zero]) (fun _ => rfl)
  calc
    _ = (M * G * M).rank := congrArg Matrix.rank z.symm
    _ ≤ (M * G).rank := rank_mul_le_left _ _
    _ = (M.submatrix id J * G.submatrix J id).rank := congrArg Matrix.rank span.symm
    _ ≤ (M.submatrix id J).rank := rank_mul_le_left _ _
    _ ≤ k := by simpa only [Fintype.card_fin] using rank_le_card_width (M.submatrix id J)

end Selected

variable {M : Matrix m n F} {s : State m n F d}

theorem Good.advance (h : Good M s) {i : m} {j : n} (p : residual M s.G i j ≠ 0) :
    Good M (step M s i j) := by
  obtain ⟨I,J,sel⟩ := h.sel
  refine ⟨⟨Fin.cons i I, Fin.cons j J, sel.advance p⟩, ?_, ?_⟩
  · intro fits
    change s.k + 1 ≤ d at fits
    let t : Fin d := ⟨s.k, fits⟩
    ext a b
    change _ = (M * corrector M s.G i j * M) a b
    rw [mul_corrector_mul, ← h.factors (by omega), Matrix.mul_apply, Matrix.mul_apply]
    let v := residual M s.G a j * (residual M s.G i j)⁻¹ * residual M s.G i b
    have extra : v = ∑ q : Fin d, if q = t then v else 0 := by simp
    rw [show residual M s.G a j * (residual M s.G i j)⁻¹ * residual M s.G i b = _ from extra,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : q = t
    · subst q
      have blank : s.U a t = 0 := h.blank a t le_rfl
      simp only [step, State.U, State.V, of_apply, blank, show t.val = s.k from rfl, if_true,
        zero_mul, zero_add, v, mul_assoc]
    · have neq : q.val ≠ s.k := fun eq => hq (Fin.ext eq)
      simp [step, State.U, State.V, hq, neq]
  · intro a q hq
    change s.k + 1 ≤ q.val at hq
    change (if q.val = s.k then _ else s.U a q) = 0
    rw [if_neg (by omega), h.blank a q (by omega)]

theorem Good.cap (h : Good M s) : s.k ≤ Fintype.card n := by
  obtain ⟨_,J,sel⟩ := h.sel
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective J sel.colInj

theorem Good.rank_eq (h : Good M s) (z : residual M s.G = 0) : s.k = M.rank := by
  obtain ⟨_,_,sel⟩ := h.sel
  exact le_antisymm sel.lower (sel.upper (sub_eq_zero.mp z).symm)

theorem Good.exhausted (h : Good M s) (full : Fintype.card n ≤ s.k) :
    residual M s.G = 0 := by
  ext i j
  by_contra p
  have cap := (h.advance (i := i) (j := j) p).cap
  change s.k + 1 ≤ Fintype.card n at cap
  omega

end BoundedRank.LA
