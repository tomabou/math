import FastLDMI.Audit.History.Page
import FastLDMI.Global.Raw.Store

/-! # The history statistic reads only unlabelled state -/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code
  Global Tier.Install Tier.Service Tier.Tail

set_option synthInstance.maxSize 1500

variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {p : Global.Bank m i K} {v : Vouchers} {k : Global.Prices}
    {b c : Fin i → ℤ} {P : Entry.Canopy (Fin m) (Fin i) K}
    {y : Dual.Result m i (Global.Slot m i K)}
    {h : 0 < m} {W t : ℕ}

open Signed CallTree
variable {A : Dual.Instance i K} {R N : ℕ}
    {x : ChartNode m i (Global.Slot m i K)}

open CallTree

def plain (d : Command (engine p)) : Command (Raw.machine p) :=
  ⟨Raw.lower Labeled.raw d.source,d.request,d.result.raw,d.ticks,d.run.1⟩

theorem plain_target (d : Command (engine p)) :
    (plain d).target = Raw.lower Labeled.raw d.target := by
  obtain ⟨x,q,y,w,r⟩ := d
  cases q <;> rfl

theorem raw_replay {z : ChartNode m i (Global.Slot m i K)}
    {l : List (Command (engine p))} (r : CallTree.Replay (engine p) x l z) :
    CallTree.Replay (Raw.machine p) (Raw.lower Labeled.raw x) (l.map plain)
      (Raw.lower Labeled.raw z) := by
  induction r with
  | empty => exact .empty _
  | step c _ ih =>
    apply CallTree.Replay.step (plain c)
    rw [plain_target]
    exact ih

def rawPrices (s : Raw.Page m i K) := s.mem.snap.tree.q

def itinerary (j : Page p) := (commands j.log).map plain

theorem unlabelled (j : Page p) :
    CallTree.Replay (Raw.machine p) (Raw.lower Labeled.raw j.start) (itinerary j)
        (Raw.lower Labeled.raw j.last) ∧
    (itinerary j).map Command.ticks = (commands j.log).map Command.ticks ∧
    (itinerary j).map Command.request = (commands j.log).map Command.request ∧
    drift j = variation rawPrices (itinerary j) := by
  refine ⟨raw_replay j.path.replay,?_,?_,?_⟩
  · rw [itinerary,List.map_map]; rfl
  · rw [itinerary,List.map_map]; rfl
  · rw [itinerary,variation,List.map_map]; rfl

end FastLDMI.Audit.History
