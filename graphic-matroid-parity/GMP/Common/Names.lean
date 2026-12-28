import GMP.Common.Truth
import GMP.Common.Mix

/-!
# The two physical names of a transformed exit

The first input name is the first unit in the frozen slot. The cut
name refers to the innermost positive cut containing that slot.
-/

namespace GMP.Common

open GMP.Cost GMP.Trail GMP.Graphic

def names (x : Extract) : Run (Library × ℕ × ℕ) :=
  Cost.bind (Cost.add x.2.2.2 1) fun f =>
  Cost.bind (Cost.frame point (x.2.1,x.1,x.2.1,x.2.2.1,f)) fun z =>
    ret (z.2.1,z.1,z.2.2)

theorem names_checked : Checked Bit names := by certify_cost [point_checked]

theorem names_spec (L : Library) (v i g : ℕ) :
    let z := point (L,v,i,g+1)
    names (L,v,i,g) = ((z.1.1,v,z.1.2),z.2+3) := by
  simp only [names,Cost.bind,Cost.add,frame,ret]
  exact Prod.ext rfl (by dsimp; omega)

theorem names_price : ∃ c, ∀ L v i g, (names (L,v,i,g)).2 ≤ c*(1+L.2.1) := by
  obtain ⟨c,b⟩ := point_price
  refine ⟨c+3,fun L v i g => ?_⟩
  rw [names_spec,Nat.add_mul]
  dsimp only
  have p := b L v i (g+1)
  omega

end GMP.Common

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix
open GMP.Trail GMP.Search.Names

variable {v w p q : Node n m} {L : Library}
  {l u₁ u₂ : List (Node n m × Node n m)} {r : ℕ → Node n m}

theorem high_names (ok : Valid h L) :
    ∃ r : ℕ → Node n m, ∀ i x, h.Switch x i → ∀ v, (h.code x).1 = some v →
      let z := (Common.names (L,num v,h.CutId i,h.level x)).1
      z.1 = L ∧ Original G s z.2.1 ∧ Original G s z.2.2 ∧
        h.BoundaryName r i x z.2.2 ∧
        h.coefficients (h.unitBasis x) = unitOf z.2.1 + unitOf z.2.2 := by
  obtain ⟨r,gate⟩ := h.passage ok.lineage
  refine ⟨r,fun i x on v fst => ?_⟩
  obtain ⟨back,real,marker,value⟩ := h.single ok gate on.2.2.1 on.2.2.2 fst
  rw [Common.names_spec,h.switched ok on]
  refine ⟨back,.inr ⟨v,rfl,h.direct_origin on.2.2.1 on.2.2.2 fst⟩,real,marker,?_⟩
  rw [value]
  exact congrArg (· + _) (funext fun u => (unitOf_name v u).symm)

end GMP.Panels.FrozenChart
