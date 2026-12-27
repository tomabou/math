import WLMI.ThreadBits.EpochStep

/-! # Search repetition, timeouts, and terminal flush -/
noncomputable section
namespace WLMI.ThreadBits.EpochChecks
open WLMI.History WLMI.Height WLMI.Panel WLMI.Epoch WLMI.Model
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b τ l j m r a h b₀ j₀ M χ : ℕ} {J : Bands.Rack K n h}
    {E : Engine J d k l b₀ j₀ M χ τ} {α : Weave.Good K l} {w : Base K n d}

set_option maxRecDepth 8192
set_option maxHeartbeats 240000

theorem Ready.run (he : Ready C α E (cost C.g n d k a d) j)
    (L : Laws C) (T : ℕ) (hb : Joint C.g (BaseCells w) a) (x : Raw J d k l)
    (hx : x.1.1 = α.val) (hs : Safe w x.2.1.2) :
    C.safe j (tree (Epoch.run E T)) ((port he.rack E).repr x) := by
  apply L.option _ (fun _ => C.free rfl) (fun _ _ => C.free rfl)
  refine L.roundAt (Twin.Proofs.WLMI.Epoch.step C.link he.rack E E he.twin (Epoch.bound n) T) x x.2
    (Runs.plain rfl (by threadOut C; rfl)) (fun _ z => Safe w z.1.2) hs ?_
  intro i hi y hy
  refine ⟨he.step L T hb (x.1,y) hx hy,?_⟩
  intro z hz
  have hh : Exact E.press x.1.1 := by rw [hx]; exact exact_good E.press α
  have hv := step_safe E (Epoch.bound n) T (x.1,y) hy hh
  rw [hz] at hv
  exact hv

theorem close {H : Press K l n d k τ} (hp : Panels.Ready C α H b j)
    (x : Walk K n d k) (hv : Joint C.g (Values x.2.B) b) :
    C.safe j (tree (Epoch.closeCode H).program)
      ((domainOf (Twin.Proofs.WLMI.Epoch.closeCode C.link H H hp.mirror)).repr (α.val,x)) := by
  apply C.branch (C.free rfl) _ (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair _ (C.free rfl)
  apply C.seq (C.free rfl)
  threadOut C
  exact hp.flush hv x.2.s

end WLMI.ThreadBits.EpochChecks
end
