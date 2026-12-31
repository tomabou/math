import Rank2.OnlineFrame.Minimum
import Rank2.OnlineFrame.Pulse
import Rank2.OnlineFrame.Freeze

/-! One pulse per factor, with online generation of successors.
Only a single state and the latest materialized names are retained. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

variable [Fintype I] [Fintype J] [Address I] [Address J] [Listing I] [Listing J]
  [Numbered I] [Numbered J] [Ranked I] [Ranked J] [DecidableEq I]
  {m : Bank A I J} {k : Tail A B I J}

open OnlineLocal Numbered
variable [DecidableEq J] [Fintype T] [Address T] [Numbered T] [Ranked T]
    {u : Bank A I T} {v : Bank A T J} {f : ℕ}

@[macro_inline] def seriesEC (x : ∀ i j, EC (u i j) c f) (y : ∀ i j, EC (v i j) c f)
    (hc : 3*f+1500 ≤ c) (hi : Listing.fee I ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) :
    ∀ L, FF' (series u v (ordered Finset.univ) L) readNames (c+64) (1+(size I+1)) := by
  let z := (code (I:=T)).symm
  rw [← Ranked.listed,← suffix_all]
  -- For the initial label map the caller supplies a direct lookup as well.
  refine spanLoop z
    (P:=fun l => ∀ L, FF' (series u v l L) readNames (c+64) (1+(size I+1)))
    (fun _ L => ?_) (fun i l ih L => ?_) _ le_rfl
  · rw [series]
    exact freeze EC.snd L
  rw [series]
  let e := cycleEC (u:=fun j _ => u j i) (v:=fun _ j => v i j)
    (fun j _ => x j i) (fun _ j => y i j) hc hi hj h L
  exact relay (e.save EC.fst) (cycle_cost L _ _) (fun d => ih () (readNames d))
    (by omega)

end Rank2.OnlineFrame
