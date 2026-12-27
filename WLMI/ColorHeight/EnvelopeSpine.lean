import WLMI.ColorHeight.EnvelopeSeats
import WLMI.ThreadBits.Races
import WLMI.ThreadBits.SpineEdit
import WLMI.ThreadBits.SurveyPortal

/-! # Assembly of the fast reduced-width digit interface -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open WLMI.Flag.Tiers WLMI.Skin
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r u J i j b : ℕ}

def spineBill (C : Machine K) (Z : Spine.Supply) (n r i b : ℕ) :=
  let a := Seats.tableauCost C n r i b
  let e := Pending.cellsFee C n a (SpineChecks.count n)
  SpineChecks.price C Z n (PivotBits.budget C.g n a) e +
    (SpineChecks.partFee C (Seats.basisCost C r b) e +
     Scanning.portalCost (Rapid.length (n+n)) (Rapid.depth (n+n)) (Rapid.bins (n+n)))

theorem portalCap : Cap fun x => Scanning.portalCost (Rapid.length (x.n+x.n))
    (Rapid.depth (x.n+x.n)) (Rapid.bins (x.n+x.n)) := by
  unfold Scanning.portalCost Rapid.depth Rapid.bins
  cap_cost

theorem spineCap (Z : Spine.Supply) : Cap fun x => spineBill x.C Z x.n x.r x.i x.b := by
  have ha := tableauCap
  have hb : Cap fun x => SpineChecks.count x.n := by
    unfold SpineChecks.count Spine.steps Layer.limit
    cap_bound
  have hv := Cap.cells Cap.n ha hb
  have ht := Cap.enlarged (Cap.pivot Cap.n ha) hv
  have hq := Cap.basis Cap.r Cap.b
  have hp := portalCap
  unfold spineBill SpineChecks.price SpineChecks.partFee Spine.side
  dsimp only
  cap_cost

theorem spineReady (L : Laws C) (R : Scanning.RunsPair C) (Z : Spine.Supply)
    (e : Skin.Local.Size n r u J) (h : spineBill C Z n r i b ≤ j) :
    SpineChecks.Paid C (Three.gear e.length) (Spine.kit e.length (Warm.height e.length))
      (Skin.Local.tick Z e) (Seats.basisCost C r b) (Seats.tableauCost C n r i b)
      (SpineChecks.count n) j := by
  have h₁ := le_trans (Nat.le_add_right _ _) h
  have h₂ := le_trans (Nat.le_add_left _ _) h
  have w := SpineChecks.ready L Z e.length e.big e.near (Rapid.depth (n+n)) (samples J)
    (PivotBits.budget C.g n (Seats.tableauCost C n r i b))
    (Pending.cellsFee C n (Seats.tableauCost C n r i b) (SpineChecks.count n))
  exact ⟨Twin.Proofs.WLMI.Spine.kit C.link e.length (Warm.height e.length),
    SpineChecks.sound e.length (Warm.height e.length),
    ⟨w.twin,w.le.trans h₁,fun hz t f => C.mono (w.safe hz t f) h₁⟩,
    Scanning.portal_le L R (Three.gear e.length) h₂⟩

end WLMI.ThreadBits.Digits
