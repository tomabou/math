import FastLDMI.Audit.Price.Segments

/-! # Recover the same commands by scanning only the leaves used to compute the public cost -/

open LDMI
namespace FastLDMI.Audit.Price
open Envelope Reduction Reduction.Physical Whole Global Numeric Numeric.Dispatch History CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [DecidableEq K] {n x y W : ℕ} {m i : ℕ}
    {p : Global.Bank m i K} {q : Core n x y K}

variable {w : Backend n x y K}

def leafRequest : Bottom w → Option (Command w.engine)
  | .nested (.engine i) => commandPart i
  | _ => none

def requests (f : Forest w) := (CallTree.leaves f).filterMap leafRequest

theorem noRequests {A B : Type} (l : List A) :
    l.filterMap (fun _ => (none : Option B)) = [] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

omit [DecidableEq K] in
theorem child_requests {s : InputOf w} (d : Work w s) :
    ((d.log.map (Bottom.nested (v:=w))).filterMap leafRequest) = commands d.numerical := by
  simp only [Child.log,List.map_append,List.filterMap_append,List.map_map,
    List.filterMap_map,Function.comp_def,leafRequest,List.map_cons,List.map_nil,
    List.filterMap_cons,List.filterMap_nil,List.append_nil]
  simp only [noRequests,List.append_nil,List.nil_append]
  rfl

theorem actions (f : Forest (seat n x y q)) :
    requests f = (segments f).flatMap Segment.actions := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    have h : requests (a::f) = (bottoms a).filterMap leafRequest ++ requests f :=
      List.filterMap_append
    rw [h,ih]
    cases a with
    | reduction | scaling => rfl
    | first a d | next a d =>
      rw [bottoms,child_requests]
      rfl

end
end FastLDMI.Audit.Price
