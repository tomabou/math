import WLMI.ThreadBits.SurveyForest
import WLMI.ThreadBits.SurveyOrder

/-! # Charging the inner-product oracles used by both distance procedures -/
noncomputable section
namespace WLMI.ThreadBits.Scanning
open WLMI.Twin (tree)
variable {K : Type} [Field K] [DecidableEq K] {n m S h l d : ℕ}

structure Protocol (R : Near.Oracle K d m S h l) : Prop where
  load : Easy (tree R.load.program) h
  remove : Easy (tree R.remove.program) h
  ask : Easy (tree R.ask.program) 0

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem oracle (hm : 0 < m) (hs : m ≤ S) (hh : m ≤ 2^h) :
    Protocol (Near.oracle (K:=K) (d:=d) (l:=l) hm hs hh) := by
  have H := Forests.balanced (K:=K) (d:=d) l h hm hh
  refine ⟨?_,H.erase,H.pick⟩
  apply Easy.after _ (H.load hs (hm.trans_le hs))
  apply clean.pair rfl
  apply clean.pair _ rfl
  apply clean.seq rfl
  exact clean.seq (Orders.sort rfl hm) (clean.pair rfl (Orders.sort rfl hm))

end WLMI.ThreadBits.Scanning
