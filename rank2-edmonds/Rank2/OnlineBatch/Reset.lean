import Rank2.OnlineBatch.Fresh
import Rank2.OnlineBatch.Neighbors
import Rank2.Large.Guide

/-! Refresh the district of every label by a dictionary traversal.
A lookup in the old version is only performed for unchanged labels. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Districts
open Large Listing
variable {X : Type} [Fintype X] [Address X] [Listing X] [DecidableEq X]
    {c : ℕ} {E : Wire}

@[macro_inline] def choose (p : Districts X) (D : Slots X (Finset X)) (x : X)
    (hc : limit (Fintype.card X)+5 ≤ c := by decide) :
    EF (p.logical.chooseGroup (Slots.view id D) x) c 0 := by
  unfold Zones.chooseGroup
  exact EF'.test (EC.atIdx EC.arg x (by omega))
    (fun _ => EF'.pull D x (p:=fun s => Flow.ret s) (v:=id) (fun s => EF.ret s))
    (fun _ => p.group.access x (p:=fun s => Flow.ret s) (fun s => EF.ret s)) (by omega)

@[noinline, nospecialize] def reset (p : Districts X) (S : Finset X) (D : Slots X (Finset X))
    (hc : limit (Fintype.card X)+2*fee X+10 ≤ c := by decide) :
    EF' (p.logical.reset (E:=E) S (Slots.view id D)) Districts.logical c (3*fee X+16) := by
  let e := EF.everyFresh (c:=c) (p:=p.logical.chooseGroup (Slots.view id D)) p.group.view
    ∅ (fun i => p.choose D i (by omega)) (by omega)
  let q := e.map (f:=fun r => (⟨S,r⟩ : Zones X)) (out:=Districts.logical)
    (fun t => ⟨S,Reader.fromSlots t⟩) (fun _ => rfl)
  exact (q.runOn (EC.buildSet S (by omega))).mono le_rfl (by omega)

end Rank2.Online.Batch.Districts
