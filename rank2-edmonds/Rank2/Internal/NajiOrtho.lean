import Rank2.Internal.NajiGraph
/-! Two failures of vertex deletion force a split with a two-vertex side.
We use binary vectors of length three, avoiding the general theory of
isotropic systems. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open Set
variable {V : Type} {E : V → V → Prop} {v : V} {S T R U : Set V}

abbrev Triple := Prop × Prop × Prop
def ortho (x y : Triple) := (x.1 ∧ y.1) ↔ ¬((x.2.1 ∧ y.2.1) ↔ (x.2.2 ∧ y.2.2))
set_option maxHeartbeats 1200000 in
theorem ortho_test (x y a b : Triple) (hx : x ≠ (False,False,False)) (hy : y ≠ (False,False,False))
    (ha : a ≠ (False,False,False)) (hb : b ≠ (False,False,False)) (hxy : x ≠ y) (hab : a ≠ b)
    (e : ortho x a) (f : ortho x b) (g : ortho y a) (h : ortho y b) : False := by
  rcases x with ⟨i1,i2,i3⟩
  rcases y with ⟨d,e,f⟩
  rcases a with ⟨g,h,i⟩
  rcases b with ⟨j,k,l⟩
  simp only [Triple,Ne,Prod.mk.injEq,ortho] at *
  grind (splits := 16)

end Rank2.Internal.Naji
