import Rank2.Internal.FuseMap
import Rank2.Index.Store
import Rank2.Large.Side

/-! During a strict merge, each weight on the affected fibre is
overwritten separately. The old arguments remain available throughout
the scan, including when the left endpoint was already modified. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Fuse
open Flat Large Large.Flow Code Run
open Internal (Cost Low)
variable {m w h : ℕ} {K : Type} [Field K] [DecidableEq K]
  {H : Flat m K} {R : Route m} {g : Gauge K} {c : K} {t : Ends m} {d : Change m}
  {i j : Line m} {s : Bool} {L : List (Line m)} {W : Wire}


abbrev Tape (m : ℕ) := Both (Arg m) (Weights m)

def data (H : Flat m K) (t : Ends m) (c : K) (d : Change m) (L : List (Line m)) :
    Tape m K := ((H.wt,c),weights H t c d L)

def amend (t : Ends m) (d : Change m) (i : Line m) : Code (Tape m) (Tape m) :=
  .pair .fst (.write .snd (.addr i) (.seq .fst (.mul (.atIdx .fst i) (multiplier t d))))

theorem input_low (hr : Ready g h H t c) : Low g (tax m h) (Arg m) (H.wt,c) :=
  ⟨hr.left.low.mono (ticket _ _).1,hr.coeff.trans (ticket _ _).2.1⟩

theorem out_low (hr : Ready g h H t c) :
    Low g (tax m h) (Weights m) (weights H t c d L) := by
  intro a
  change height g (weights H t c d L a) ≤ tax m h
  unfold weights
  split
  · exact (((hr.left.get a).mul (hr.mul d)).weaken le_rfl (by unfold tax; omega)).low
  exact (hr.width.low hr.valid a).trans (ticket _ _).1

theorem amend_ok (hr : Ready g h H t c) (hi : H.root i = d.i) :
    Cost g (amend t d i) (data H t c d L) (data H t c d (i::L)) 12 (tax m h) := by
  have ha := Cost.fst (D:=Weights m) (input_low hr) (weights H t c d L)
  have hb := Cost.snd (A:=Arg m) (H.wt,c) (out_low (d:=d) (L:=L) hr)
  have hc := (Cost.addr g (A:=Tape m) (data H t c d L) i).weaken
    le_rfl (Nat.zero_le (tax m h))
  have hx := (ha.seq ((hr.left.get i).mul (hr.mul d))).weaken le_rfl
    (show _ ≤ tax m h by unfold tax; omega)
  unfold data
  rw [weights_set hi]
  exact (ha.pair (Keys.store hb hc hx)).weaken le_rfl (max_le le_rfl le_rfl)

end Rank2.Local.Fuse
