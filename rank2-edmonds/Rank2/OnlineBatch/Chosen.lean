import Rank2.OnlineBatch.Packed
import Rank2.OnlineBatch.Choice

/-! A determinant claim can request a merged color, an old direct
color, or a prescribed empty class. All cases inspect bounded counters. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Registered
open Large Large.Batch.ClaimIndex Assemble Dye Listing
variable {m r c : ℕ} {W : Wire}

@[noinline, nospecialize] def directMask (u : Registered m r)
    (i : Large.Batch.Stamp r) (j : Fin i.val)
    (hc : 16 ≤ c := by decide) :
    EF (select (A:=W) (direct (bundle u.logical.data.table i.val j))) c
      (charge r) := by
  let d := u.part.data
  let b := colours (r^8)
  have hl := limit_mono (show Fintype.card (Fin i.val) ≤ b by
    rw [Fintype.card_fin];exact i.isLt.le)
  refine EF'.mono (a:=limit b+(limit (Fintype.card (Fin i.val))+46+1)+1)
    ?_ le_rfl (by change _≤6*limit b+64;omega)
  refine EF'.fetch (fun _ => find d i.val) (find_value d _) (find_work d _) (find_peak d _) ?_
  intro X hX
  change EF (select (A:=W) (direct ((Dye.lookup d i.val).1.view j))) _ _
  rw [←hX]
  exact X.1.access j (p:=fun E => select (direct E)) (fun E => gatherMask (direct E) hc)

@[noinline, nospecialize] def checked (u : Registered m r) (i j : Large.Batch.Stamp r)
    (hc : 16 ≤ c := by decide) :
    EF (groups (W:=W) u.logical i j) c (charge r+1) := by
  refine onTest (i.val < u.part.count+1 ∧ j.val < u.part.count+1) ?_ ?_
  · intro h
    rw [groups,dite_eq_left (show admitted u.logical i j from h)]
    exact u.packedMask ⟨_,h.1⟩ ⟨_,h.2⟩ hc
  intro h
  rw [groups,dite_eq_right (show ¬admitted u.logical i j from h)]
  exact (EF.ret ∅).mono le_rfl (by unfold charge;omega)

@[noinline, nospecialize] def chosenMask (u : Registered m r) (t : Large.Batch.Badge r)
    (hc : charge r+3 ≤ c := by decide) :
    EF (chosen (W:=W) u.logical t) c (charge r+2) := by
  have hu : 16 ≤ charge r := by unfold charge;omega
  refine onTest (t.1=true) ?_ ?_
  · intro h
    rw [chosen,ite_eq_left h]
    refine EF'.mono (a:=0) ?_ le_rfl (Nat.zero_le _)
    refine EF'.test (a:=0) (b:=charge r+1) (d:=1) ?_
      (fun _ => u.checked t.2.1 t.2.2 (by omega)) (fun _ => EF.ret ∅) (by omega)
    change EC (Tests.both (.le (.number t.2.1.val) (.number u.part.count))
      (.le (.number t.2.2.val) (.number u.part.count))) c 0
    emit_ec
  intro h
  rw [chosen,ite_eq_right h]
  refine onTest (t.2.2.val < t.2.1.val) ?_ ?_
  · intro h
    rw [dite_eq_left h]
    exact u.directMask t.2.1 ⟨_,h⟩ (by omega)
  intro h
  rw [dite_eq_right h]
  exact (EF.ret ∅).mono le_rfl (by omega)

end Rank2.Online.Batch.Registered
