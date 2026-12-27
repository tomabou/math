import WLMI.ThreadBits.SpineUndo
import WLMI.ThreadBits.SparseDispatch

/-! # Narrow tickets and their bounded field operands -/
noncomputable section
namespace WLMI.ThreadBits.SpineChecks
open WLMI.History WLMI.Model WLMI.Spine WLMI.Delay WLMI.MM WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value)
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Near (Stored)
open WLMI.PivotBits.TraceCheck (plain cat fork)
open SparseChecks (plain_opt ask)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n h r l a b j c : ℕ} {J : Kit K n h} {M : Motor K n r h l}
    {A : Mat K n (n+n)}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem Sound.attempt (hs : Sound J) (d r l : ℕ) :
    plain (tree (Spine.tryCode J (r:=r) (l:=l) d).program) :=
  plain_opt (cat rfl (right hs.row d r l)) rfl rfl

theorem Sound.node (hs : Sound J) (L : Laws C) (hm : Mirror C J)
    (d : ℕ) (x : NodeIn J r l) (hp : Joint C.g (Stored x.2.2.1.1.1.1.1) b) :
    C.safe b (tree (Spine.nodeCode J (r:=r) (l:=l) d).program)
      ((domainOf (Twin.Proofs.WLMI.Spine.nodeCode C.link J J hm d)).repr x) := by
  apply L.option
  · apply C.seq (C.free rfl)
    threadOut C
    exact left L hm hs.forest (x.1,x.2.2.1,x.2.2.2.1) hp
  · exact fun _ => C.free rfl
  · exact fun _ _ => C.free (cat rfl (hs.attempt d r l))

theorem Sound.decide (hs : Sound J) (L : Laws C) (hm : Mirror C J)
    (d : ℕ) (x : Decision J r l) (hp : Joint C.g (Stored x.2.2.1.1.1.1.1) b) :
    C.safe b (tree (Spine.decideCode J (r:=r) (l:=l) d).program)
      ((domainOf (Twin.Proofs.WLMI.Spine.decideCode C.link J J hm d)).repr x) := by
  apply L.optRepr (ask n (n+n)) x.2.2.2
  · exact C.free rfl
  · threadOut C; rfl
  · exact fun _ => C.free (cat (plain_opt (plain_opt (cat rfl hs.race.best) rfl rfl) rfl rfl) rfl)
  · intro u _
    apply C.seq (C.free rfl)
    threadOut C
    exact hs.node L hm d (x.1,x.2.1,x.2.2.1,u) hp

theorem Sound.query (hs : Sound J) (L : Laws C) (hm : Mirror C J)
    (d : ℕ) (x : StepIn J r l) (hp : Joint C.g (Stored x.2.1.1.1.1.1) b) :
    C.safe b (tree (Spine.askCode J (r:=r) (l:=l) d).program)
      ((domainOf (Twin.Proofs.WLMI.Spine.askCode C.link J J hm d)).repr x) := by
  apply C.pair (C.free rfl)
  apply C.seq (C.free rfl)
  threadOut C
  exact hs.decide L hm d (x.1.1,x.1.2.1,x.2.1,x.2.2.2) hp

end WLMI.ThreadBits.SpineChecks
end
