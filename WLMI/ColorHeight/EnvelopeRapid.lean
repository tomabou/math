import WLMI.ColorHeight.EnvelopeOps
import WLMI.ColorHeight.GuardDense
import WLMI.ThreadBits.RapidActual

/-! # Uniform fee for every delayed dense refinement -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open WLMI.Flag.Tiers
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

theorem normalCap (S : MM.Square) : Cap fun x => Normal.fee x.C S x.n := by
  unfold Normal.fee
  cap_cost

def rapidBill {K : Type} [Field K] [DecidableEq K] (C : Machine K) (M : MM.Shapes) (n b : ℕ) :=
  RapidChecks.price C M (n+n) n (Rapid.length (n+n)) (Rapid.depth (n+n))
    (Rapid.bins (n+n)) (PivotBits.budget C.g n b)

theorem rapidCap (M : MM.Shapes) : Cap fun x => rapidBill x.C M x.n x.b := by
  unfold rapidBill RapidChecks.price RapidChecks.openFee RapidChecks.probes RapidChecks.rawFee
    Scanning.shortCost Scanning.cost RapidChecks.count Layer.limit Rapid.depth Rapid.bins
  cap_cost

theorem rapidReady {K : Type} [Field K] [DecidableEq K]
    {C : Machine K} (L : Laws C) (R : Scanning.RunsPair C)
    (M : MM.Shapes) {n b j : ℕ} (hn : 0 < n) (l : ℕ)
    (hf : rapidBill C M n b ≤ j) :
    RapidChecks.Ready C (Rapid.device hn (Nat.le_add_right n n) l)
      M (PivotBits.budget C.g n b) (RapidChecks.count n (n+n)) j := by
  have t := RapidChecks.concrete L R hn (Nat.le_add_right n n)
    (Rapid.cap hn (Nat.le_add_right n n)) le_rfl (Rapid.length_le (n+n)) l M (PivotBits.budget C.g n b)
  exact ⟨t.twin,t.trees,t.fee.trans hf,fun x _ _ ha hb he => C.mono (t.opening x ha hb he) hf⟩

end WLMI.ThreadBits.Digits
