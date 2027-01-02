import SEDC.GraphCost
import SEDC.GraphWeight
import WeightedEdmonds.Algorithm.Binary

/-!
# Reading the graph weights

The matrix coordinates in the first block are recovered by division and
remainder. Only one graph entry is needed to compute such a weight. All
weights in the second block have the same, explicitly computed value.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC
open UCost

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
  {n : X → ℕ} {G : (x : X) → Graph (n x)}

theorem blockWeight_cost (hn : N E n) (hG : P E (fun x => graphVal (G x)))
    (z : (x : X) → Fin (n x * n x)) (hz : N E (fun x => (z x).val)) :
    I E (fun x => blockWeight (G x) (z x)) := by
  let p (x : X) : Fin (n x) × Fin (n x) := finProdFinEquiv.symm (z x)
  have hi : N E (fun x => (p x).1.val) := hz.div hn
  have hj : N E (fun x => (p x).2.val) := hz.mod hn
  have he : B E (fun x => (p x).1 = (p x).2) := (hi.eq hj).congr fun _ => Fin.val_inj
  have ha := graphVal_entry hG (i := fun x => (p x).1) (j := fun x => (p x).2) hi hj
  exact I.branch he (.const 0) (I.branch ha (.const 1) (hn.cast.add (.const 1)))

theorem graphWeight_cost (hn : N E n) (hG : P E (fun x => graphVal (G x)))
    (z : (x : X) → Fin (n x * n x + n x * n x)) (hz : N E (fun x => (z x).val)) :
    I E (fun x => graphWeight (G x) (z x)) := by
  apply I.split (hz.lt (hn.mul hn))
  · intro Y σ D e h
    let a (y : Y) : Fin (n (σ y) * n (σ y)) := ⟨(z (σ y)).val, h y⟩
    have hc := blockWeight_cost (hn.comp e) (hG.comp e) a (hz.comp e)
    exact hc.congr fun y => by rw [graphWeight, dif_pos (h y)]
  · intro Y σ D e h
    exact ((hn.comp e).cast.add (.const 1)).congr fun y => by rw [graphWeight, dif_neg (h y)]

theorem graphWeight_access (hn : N E n) (hG : P E (fun x => graphVal (G x))) :
    UCost.RCost.Access E (fun x => graphWeight (G x)) :=
  fun e z hz => graphWeight_cost (hn.comp e) (hG.comp e) z hz

end SEDC
end
