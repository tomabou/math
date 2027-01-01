import FastLDMI.Arms.Layered

/-! # Closing a plane given by an independent family of columns

Duality supplies the reverse containment of the conormal description.
The resulting determinant test is a principal minor on the column
indices. All arguments also hold in characteristic two.
-/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {U V K : Type} [Fintype U] [Fintype V] [Field K]
    {P : Matrix U V K} {B : Matrix V V K} {R : Rep V K} {s : Finset U}

def gram (P : Matrix U V K) (B : Matrix V V K) : Matrix U U K :=
  Matrix.of fun i j => P i ⬝ᵥ B *ᵥ P j

omit [Fintype U] in
theorem gram_alt (P : Matrix U V K) (h : Alt B) : Alt (gram P B) :=
  ⟨fun i => Star.alternating h (P i),fun i j => Star.alternate h (P i) (P j)⟩

omit [Fintype U] in
theorem gram_eq (P : Matrix U V K) (B : Matrix V V K) :
    gram P B = P * (B * Pᵀ) := by
  ext i j
  simp only [gram,Matrix.of_apply,mulVec,dotProduct,Matrix.mul_apply,transpose_apply]

theorem gram_mv (P : Matrix U V K) (B : Matrix V V K) (x : U → K) (i : U) :
    mv (gram P B) x i = P i ⬝ᵥ B *ᵥ (x ᵥ* P) := by
  change (gram P B *ᵥ x) i = _
  rw [gram_eq,←mulVec_mulVec,←mulVec_mulVec,mulVec_transpose]
  rfl

def orthogonal (P : Matrix U V K) (s : Finset U) (y : V → K) :=
  ∀ i ∈ s, P i ⬝ᵥ y = 0

structure Conormal (P : Matrix U V K) (s : Finset U) (R : Rep V K) : Prop where
  plane : Plane R
  independent : ∀ x, Supp s x → x ᵥ* P = 0 → x = 0
  position : ∀ u, On R u → ∃ x, Supp s x ∧ pos u = x ᵥ* P
  momentum : ∀ u, On R u → orthogonal P s (mom u)

theorem orthogonal.dot {x : U → K} {y : V → K} (h : orthogonal P s y)
    (m : Supp s x) : (x ᵥ* P) ⬝ᵥ y = 0 := by
  rw [← dotProduct_mulVec,dotProduct]
  apply sum_eq_zero
  intro i _
  by_cases k : i ∈ s
  · exact mul_eq_zero_of_right _ (h i k)
  rw [m i k,zero_mul]

namespace Conormal
variable [DecidableEq V] (q : Conormal P s R)
include q

theorem on {u : H V → K} {x : U → K} (m : Supp s x) (e : pos u = x ᵥ* P)
    (g : orthogonal P s (mom u)) : On R u := by
  apply q.plane.selfdual
  intro v a
  obtain ⟨z,n,vz⟩ := q.position v a
  rw [polar_eq ∅,mom_eq,mom_eq,pos_eq,pos_eq,e,vz,dotProduct_comm (mom v),
    dotProduct_comm (mom u),g.dot n,(q.momentum v a).dot m,zero_add]

theorem close (B : Matrix V V K) :
    Shows (slide B * R) ∅ ↔ Reg (gram P B) s := by
  constructor
  · intro ok x hx
    let u := Sum.elim (x ᵥ* P) (-(B *ᵥ (x ᵥ* P)))
    have onR : On R u := by
      apply q.on hx.1 rfl
      intro i k
      change P i ⬝ᵥ (-(B *ᵥ (x ᵥ* P))) = 0
      rw [dotProduct_neg,←gram_mv,hx.2 i k,neg_zero]
    have vanished := (onR.map (slide B)).erase ok (by
      rw [mom_eq,slide_mv]
      change B *ᵥ (x ᵥ* P) + -(B *ᵥ (x ᵥ* P)) = 0
      exact add_neg_cancel _)
    rw [slide_mv] at vanished
    exact fun i => congrFun (q.independent x hx.1
      (funext fun v => congrFun vanished (inl v))) i
  intro ok
  apply shows_iff.mpr
  intro u e
  let y := R *ᵥ u
  have m : On R y := ⟨u,rfl⟩
  obtain ⟨x,hx,v⟩ := q.position y m
  rw [mom_eq,←mulVec_mulVec,slide_mv] at e
  change B *ᵥ pos y + mom y = 0 at e
  rw [v] at e
  have g : Null (gram P B) s x := by
    refine ⟨hx,fun i k => ?_⟩
    rw [gram_mv,add_eq_zero_iff_eq_neg.mp e,dotProduct_neg,q.momentum y m i k,neg_zero]
  have n : x = 0 := funext (ok _ g)
  rw [n,zero_vecMul] at v
  rw [n,zero_vecMul,mulVec_zero,zero_add] at e
  exact q.plane.inj ((pos_mom (x := y) (y := 0) v e).trans (mulVec_zero _).symm)

end Conormal
end FastLDMI.Arms
