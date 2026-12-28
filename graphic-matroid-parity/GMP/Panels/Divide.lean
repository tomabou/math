import GMP.Panels.ResidueRelabel
import GMP.Restart

namespace GMP.Panels.Subdivision

open Finset Sum Matrix Equiv UMP.Augment

variable {X I C : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
  {A : Matrix X X Bit} {m : X → X} {b : X → Prop} {s : Finset I} {σ : Perm I}


/-- A regular minor on entire pairs with two single positions. -/
structure Section (A : Matrix X X Bit) (m : X → X) (U : Finset X) : Prop where
  closed : ∀ x ∈ U, m x ∈ U
  two : (U.filter (fun x => m x = x)).card = 2
  regular : (A.submatrix (Subtype.val : ↥U → X) Subtype.val).det ≠ 0

structure Divisible (A : Matrix X X Bit) (m : X → X) (b : X → Prop) : Prop where
  regular : A.det ≠ 0
  symmetric : ∀ x y, A x y = A y x
  swaps : ∀ x y, A x y ≠ 0 → (b x ↔ ¬b y)
  invol : Function.Involutive m
  preserves : ∀ x, b (m x) ↔ b x
  fixed : ∀ x, m x = x → b x

/-- Both axes use a common index set. -/
structure Axes (I : Type) (m : X → X) (b : X → Prop) where
  u : I → X
  v : I → X
  row : Perm I
  col : Perm I
  left : ∀ i, b (u i)
  right : ∀ i, ¬b (v i)
  inject : Function.Injective u
  inject' : Function.Injective v
  cover : ∀ x, (∃ i, u i = x) ∨ (∃ i, v i = x)
  row_mate : ∀ i, u (row i) = m (u i)
  col_mate : ∀ i, v (col i) = m (v i)

namespace Divisible

variable [DecidablePred b] (H : Divisible A m b)
include H

theorem axes : Nonempty (Axes {x // b x} m b) := by
  obtain ⟨τ,f⟩ := Residue.term H.regular
  have side (x : X) := H.swaps _ _ (f x)
  let a := fun x : {x // b x} => (⟨m x.val,(H.preserves _).mpr x.property⟩ : {x // b x})
  let c := fun x : {x // b x} =>
    (⟨τ.symm (m (τ x.val)),by
      by_contra err
      have t := (side _).mpr err
      rw [τ.apply_symm_apply,H.preserves] at t
      exact (side _).mp t x.property⟩ : {x // b x})
  have row : Function.Involutive a := fun i => Subtype.ext (H.invol _)
  have col : Function.Involutive c := by
    intro i
    apply Subtype.ext
    change τ.symm (m (τ (τ.symm (m (τ i.val))))) = i.val
    rw [τ.apply_symm_apply,H.invol,τ.symm_apply_apply]
  refine ⟨⟨Subtype.val,fun i => τ i.val,row.toPerm,col.toPerm,fun i => i.property,
    fun i t => (side _).mp t i.property,Subtype.val_injective,?_,?_,fun _ => rfl,?_⟩⟩
  · exact fun _ _ e => Subtype.ext (τ.injective e)
  · intro x
    by_cases hx : b x
    · exact .inl ⟨⟨x,hx⟩,rfl⟩
    have ok : b (τ.symm x) := by
      by_contra err
      exact hx ((τ.apply_symm_apply x) ▸ (side _).mpr err)
    exact .inr ⟨⟨_,ok⟩,τ.apply_symm_apply x⟩
  exact fun i => τ.apply_symm_apply _

end Divisible

end GMP.Panels.Subdivision

