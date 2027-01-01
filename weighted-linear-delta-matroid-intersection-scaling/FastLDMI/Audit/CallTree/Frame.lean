import FastLDMI.Audit.CallTree.Gauge

/-! # The gauge calculation precedes reuse of the old physical page -/

namespace FastLDMI.CallTree.Recursive
open Numeric Numeric.Entry Global Scaling.DigitSteps
noncomputable section
set_option maxHeartbeats 120000
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3200

variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p : Bank (rows i) i K} {v : Global.Vouchers} {k : Global.Prices}


def wrap (p : Bank (rows i) i K) (l : List (Leaf (Raw.storage (Logger.room i) p) (Raw.machine p))) :=
  l.map (installed (Logger.room i) p).content

/-- Two projections and three writes pair a first result with the empty
list. On a refinement, seven loads access the input fields and previous
record. The gauge is extracted before control enters the digit. The final
list construction and pair assembly each have distinct charges. -/
def frames : Event p → List Fragment
  | .unit o => [.unit (.digit o)]
  | .first _ d =>
    wrap p d.log ++ [.unit (.step .load),.unit (.step .load),
      .unit (.step .store),.unit (.step .store),.unit (.step .store)]
  | .next a d =>
    [.unit (.step .load),.unit (.step .load),.unit (.step .load),.unit (.step .load),
      .unit (.step .load),.unit (.step .load),.unit (.step .load),
      .unit (.calc (Raw.dump p a.2.1.2.raw)),
      .unit (.step .store),.unit (.step .store),.unit (.step .store)] ++
    wrap p d.log ++
    [.unit (.step .store),.unit (.step .store),
      .unit (.step .load),.unit (.step .load),
      .unit (.step .store),.unit (.step .store),.unit (.step .store),
      .unit (.step .load),.unit (.step .load),.unit (.step .store),.unit (.step .store)]

theorem sum_append (i j : List Fragment) :
    sumCost (i ++ j) = sumCost i + sumCost j := by simp [sumCost]

theorem wrap_time (p : Bank (rows i) i K) (l) : sumCost (wrap p l) = price l := by
  rw [wrap,sumCost,List.map_map]
  have e : Fragment.cost ∘ (installed (Logger.room i) p).content = Leaf.ticks :=
    funext (Handler.content_cost _)
  rw [e]
  rfl

theorem frame_time (e : Event p) : sumCost (frames e) = (block e).cost := by
  cases e with
  | unit => rfl
  | first a d =>
    rw [frames,sum_append,wrap_time]
    rfl
  | next a d =>
    rw [frames,sum_append,sum_append,wrap_time]
    change _ = d.time + 12 + (Raw.dump p a.2.1.2.raw).time + 5 + 4
    simp only [sumCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Fragment.cost,Piece.ticks,Child.time]
    omega

theorem wrap_safe (w : Covered p v k) (l) (f) (h : f ∈ wrap p l) : Fragment.safe f := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact Handler.content_safe (installed_safe (covered_bank w) _) _

theorem frame_safe (w : Covered p v k) (e : Event p) (f) (h : f ∈ frames e) :
    Fragment.safe f := by
  cases e with
  | unit =>
    simp only [frames,List.mem_singleton] at h
    subst f
    exact trivial
  | first =>
    rw [frames,List.mem_append] at h
    rcases h with h | h
    · exact wrap_safe w _ _ h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> exact trivial
  | next =>
    rw [frames,List.mem_append,List.mem_append] at h
    rcases h with (h | h) | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact trivial
    · exact wrap_safe w _ _ h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact trivial

end
end FastLDMI.CallTree.Recursive
