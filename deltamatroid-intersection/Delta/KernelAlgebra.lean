module

public import Delta.Approximation
public import Delta.Uneven
public import Mathlib.RingTheory.Localization.FractionRing

/-! Right kernels. Rational functions are confined to the proof layer.
The data supplied to a program consist of polynomial coefficients. -/
@[expose] public section

namespace Delta
open Polynomial Matrix Function Sum
noncomputable section

variable {F I J K L U V : Type*} [Field F]

abbrev RatF (F : Type*) [Field F] := FractionRing F[X]
abbrev inc (F : Type*) [Field F] := algebraMap F[X] (RatF F)
def over (A : Matrix I J F[X]) : Matrix I J (RatF F) := A.map (inc F)

theorem over_mul [Fintype J] (A : Matrix I J F[X]) (B : Matrix J K F[X]) :
    over (A*B) = over A * over B := Matrix.map_mul

theorem over_zero : over (0 : Matrix I J F[X]) = 0 := Matrix.map_zero _ (map_zero (inc F))

theorem over_smul (A : Matrix I J F[X]) (a : F[X]) :
    over (a • A) = inc F a • over A := by
  ext i j; simp [over,smul_eq_mul]

theorem over_cols (A : Matrix I J F[X]) (B : Matrix I K F[X]) :
    over (fromCols A B) = fromCols (over A) (over B) := by ext i (j|j) <;> rfl

theorem over_rows (A : Matrix I J F[X]) (B : Matrix K J F[X]) :
    over (fromRows A B) = fromRows (over A) (over B) := by ext (i|i) j <;> rfl

theorem over_sub (A : Matrix I J F[X]) (f : U → I) (g : V → J) :
    over (A.submatrix f g) = (over A).submatrix f g := rfl

theorem over_det [DecidableEq I] [Fintype I] (A : Matrix I I F[X]) :
    (over A).det = inc F A.det := ((inc F).map_det A).symm

theorem inc_ne {x : F[X]} : inc F x ≠ 0 ↔ x ≠ 0 :=
  IsFractionRing.to_map_eq_zero_iff.not

theorem elim_sides {R : Type*} (v : I ⊕ J → R) : Sum.elim (v ∘ inl) (v ∘ inr) = v := by
  funext x; cases x <;> rfl

theorem elim_eq {R : Type*} {x u : I → R} {y v : J → R} :
    Sum.elim x y = Sum.elim u v ↔ x = u ∧ y = v := by
  constructor
  · intro h; exact ⟨congrArg (· ∘ inl) h, congrArg (· ∘ inr) h⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem elim_zero {R : Type*} [Zero R] {x : I → R} {y : J → R} :
    Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← elim_sides (0 : I ⊕ J → R), elim_eq]
  rfl

def Onto [Fintype J] (A : Matrix I J F[X]) := Surjective (over A).mulVec

structure BasisFor [Fintype J] [Fintype K] (A : Matrix I J F[X]) (B : Matrix J K F[X]) : Prop where
  onto : Onto A
  zero : A * B = 0
  inj : Injective (over B).mulVec
  span : ∀ x, over A *ᵥ x = 0 → ∃ y, over B *ᵥ y = x

section
variable [Fintype J] [Fintype K] [Fintype L] [Fintype V]
    {A : Matrix I J F[X]} {B : Matrix J K F[X]}

theorem Onto.width [Fintype I] (h : Onto A) : Fintype.card I ≤ Fintype.card J :=
  (mulVec_surjective_iff_rank_eq_card.mp h).symm.le.trans (rank_le_card_width _)

theorem onto_square [DecidableEq J] (M : Matrix J J F[X]) : Onto M ↔ M.det ≠ 0 := by
  rw [Onto, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, over_det, inc_ne]

theorem over_bijective [DecidableEq J] {M : Matrix J J F[X]} (h : M.det ≠ 0) :
    Bijective (over M).mulVec := by
  have ho := (onto_square M).mpr h
  exact ⟨mulVec_injective_iff_isUnit.mpr (mulVec_surjective_iff_isUnit.mp ho), ho⟩

theorem BasisFor.ann (h : BasisFor A B) (x) : over A *ᵥ over B *ᵥ x = 0 := by
  rw [mulVec_mulVec, ← over_mul, h.zero, over_zero, zero_mulVec]

theorem BasisFor.cols (h : BasisFor A B) (e : V ≃ K) :
    BasisFor A (B.submatrix id e) := by
  refine ⟨h.onto, ?_, ?_, ?_⟩
  · have he := submatrix_mul A B id (Equiv.refl J) e (Equiv.refl J).bijective
    rw [h.zero] at he
    exact he.symm
  · intro x y he
    rw [over_sub, submatrix_mulVec_equiv, submatrix_mulVec_equiv] at he
    have hh : x ∘ e.symm = y ∘ e.symm := h.inj he
    exact funext fun i => by simpa using congrFun hh (e i)
  · intro x hx
    obtain ⟨y,hy⟩ := h.span x hx
    exact ⟨y ∘ e, by rw [over_sub, submatrix_mulVec_equiv]; simpa [Function.comp_assoc]⟩

theorem Onto.rowEquiv (e : U ≃ I) : Onto (A.submatrix e id) ↔ Onto A := by
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h (y ∘ e)
    refine ⟨x,funext fun i => ?_⟩
    obtain ⟨u,rfl⟩ := e.surjective i
    exact congrFun hx u
  · intro h y
    obtain ⟨x,hx⟩ := h (y ∘ e.symm)
    refine ⟨x,funext fun u => ?_⟩
    show (over A *ᵥ x) (e u) = _
    rw [hx, Function.comp_apply, Equiv.symm_apply_apply]

theorem BasisFor.rowEquiv (e : U ≃ I) (h : BasisFor (A.submatrix e id) B) : BasisFor A B := by
  refine ⟨(Onto.rowEquiv e).mp h.onto, ?_, h.inj, ?_⟩
  · ext i j : 1
    obtain ⟨u,rfl⟩ := e.surjective i
    exact congrArg (fun M : Matrix U K F[X] => M u j) h.zero
  · intro x hx
    exact h.span x (funext fun u => congrFun hx (e u))

theorem Onto.top {D : Matrix U J F[X]} (h : Onto (fromRows A D)) : Onto A := by
  intro y
  obtain ⟨x,hx⟩ := h (Sum.elim y 0)
  rw [over_rows, fromRows_mulVec, elim_eq] at hx
  exact ⟨x,hx.1⟩

theorem BasisFor.bottom (h : BasisFor A B) (D : Matrix U J F[X]) :
    Onto (fromRows A D) ↔ Onto (D*B) := by
  constructor
  · intro ht y
    obtain ⟨x,hx⟩ := ht (Sum.elim 0 y)
    rw [over_rows, fromRows_mulVec, elim_eq] at hx
    obtain ⟨z,hz⟩ := h.span _ hx.1
    exact ⟨z, by rw [over_mul, ← mulVec_mulVec, hz, hx.2]⟩
  · intro hb y
    obtain ⟨x,hx⟩ := h.onto (y ∘ inl)
    obtain ⟨z,hz⟩ := hb (y ∘ inr - over D *ᵥ x)
    rw [over_mul, ← mulVec_mulVec] at hz
    refine ⟨x + over B *ᵥ z, ?_⟩
    rw [over_rows, fromRows_mulVec, mulVec_add, hx, h.ann, add_zero, mulVec_add, hz,
      add_sub_cancel, elim_sides]

theorem BasisFor.join {D : Matrix U J F[X]} {C : Matrix K L F[X]}
    (h : BasisFor A B) (g : BasisFor (D*B) C) :
    BasisFor (fromRows A D) (B*C) := by
  refine ⟨(h.bottom D).mpr g.onto, ?_, ?_, ?_⟩
  · rw [fromRows_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.zero, g.zero, Matrix.zero_mul]
    ext (i|i) j : 1 <;> rfl
  · intro x y he
    simp only [over_mul, ← mulVec_mulVec] at he
    exact g.inj (h.inj he)
  · intro x hx
    rw [over_rows, fromRows_mulVec, elim_zero] at hx
    obtain ⟨y,hy⟩ := h.span x hx.1
    obtain ⟨z,hz⟩ := g.span y (by rw [over_mul, ← mulVec_mulVec, hy, hx.2])
    exact ⟨z, by rw [over_mul, ← mulVec_mulVec, hz, hy]⟩

end
end
end Delta
