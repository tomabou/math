import Rank2.OnlineBatch.Register
import Rank2.OnlineBatch.Assert

/-! For a packed claim, use the lookup tree of the color profile
and the two stored palettes. No lookup is a linear walk through the
previous colorings. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Rank2.Online.Batch.Registered
open Large Large.Batch.ClaimIndex Assemble Dye Listing
variable {m r c : ℕ} {W : Wire}

def charge (r : ℕ) := 6*limit (colours (r^8))+64

@[noinline, nospecialize] def packedMask (u : Registered m r)
    (i j : Fin (u.part.count+1)) (hc : 16 ≤ c := by decide) :
    EF (select (A:=W) (packed u.logical i j)) c (charge r) := by
  let q := r^8
  let n := u.part.count
  let d := u.part.data
  let f := limit (Fintype.card (Fin (n+1)))
  let t := limit (Fintype.card (Fin (n+2)))
  let z := limit (colours q)
  have hw : n+2≤colours q := u.length
  have hf : f≤z := limit_mono (by rw [Fintype.card_fin];omega)
  have ht : t≤z := limit_mono (by rw [Fintype.card_fin];omega)
  refine EF'.mono (a:=z+(z+(t+(f+(f+46+1)+1)+1)+1)+1) ?_ le_rfl
    (by change _ ≤ 6*z+64;omega)
  refine EF'.fetch (fun _ => find d n) (find_value d n) (find_work d n) (find_peak d n) ?_
  intro X hX
  refine EF'.fetch (fun _ => find d (n+2)) (find_value d _) (find_work d _) (find_peak d _) ?_
  intro Y hY
  have hr : sampleAt (profile d) q (u.part.index+1) = Y.2 := by
    have h : q^2+2*(u.part.index+1)=n+2 := by unfold n Dye.Partition.count q;omega
    rw [sampleAt,h]
    exact congrArg Prod.snd hY.symm
  change EF (select (A:=W) (I:=Line m) ⟨(Dye.lookup d (n+2)).1.view (i.succ.succAbove j),(Dye.lookup d n).2,
    sampleAt (profile d) q (u.part.index+1),u.part.mid.view j,more u.part.thin.view j⟩) _ _
  have hm : Large.more u.part.thin.view = (extendReader u.part.thin ∅).view :=
    (extend_view ..).symm
  rw [hr,←hX,←hY,hm]
  let emit := fun A B C : Finset (Line m) => select (A:=W) ⟨A,X.2,Y.2,B,C⟩
  let e := extendReader u.part.thin ∅
  exact Y.1.access (i.succ.succAbove j)
    (p:=fun A => emit A (u.part.mid.view j) (e.view j)) (fun A =>
    u.part.mid.access j (p:=fun B => emit A B (e.view j)) (fun B =>
      e.access j (p:=emit A B) (fun C => gatherMask ⟨A,X.2,Y.2,B,C⟩ hc)))

end Rank2.Online.Batch.Registered
