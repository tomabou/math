import FastLDMI.Audit.Price.Placement
import FastLDMI.Audit.DigitSteps.Optimizer

/-! # Extracting the complete arguments of every physical call

The key includes all of the retained physical state for a refinement.
It does not identify calls by their length, result or index alone. -/

namespace FastLDMI.Audit.Price
open Scaling Scaling.Driver Scaling.DigitSteps Global
set_option maxHeartbeats 140000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3700

variable {K : Type} {m i : ℕ}

abbrev Reply (m i : ℕ) (K : Type) := Dual.Result m i (Raw.Page m i K)
abbrev Solver (m i : ℕ) (K : Type) := Routines (Dual.Instance i K) (Reply m i K) i
variable {P : Solver m i K} {l : Log P}

def key : Block P → Option (Origin m i K)
  | .unit _ => none
  | .first a .. => some (.first a)
  | .next a .. => some (.next a)

def keys (l : Log P) : List (Origin m i K) := l.filterMap key

theorem keys_append (l r : Log P) : keys (l ++ r) = keys l ++ keys r :=
  List.filterMap_append

theorem keys_embed (P : Solver m i K) (l : List Op) : keys (embed P l) = [] := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem keys_guard {Z : Type} (P : Solver m i K) {h : Z → Bool} (c : Code h) (x : Z) :
    keys (guardLog P c x) = [] := by
  rw [guardLog,keys_append,keys_embed];rfl

theorem quiet (e : events l = []) : keys l = [] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b with
    | unit o =>
      cases h : mark o with
      | none =>
        apply ih
        simpa only [events,List.filterMap_cons,event,h] using e
      | some v =>
        simp only [events,List.filterMap_cons,event,h] at e
        cases e
    | first | next => cases e

theorem keys_first {x y t} (d : P.first x y t) :
    keys [Block.first x y t d] = [.first x] := rfl

theorem keys_next {x y t} (d : P.next x y t) :
    keys [Block.next x y t d] = [.next x] := rfl

theorem keys_pass (P : Solver m i K) : keys [Block.unit (P:=P) .pass] = [] := rfl

theorem keys_put (P : Solver m i K) :
    keys [Block.unit (P:=P) .writeLeft,.unit .writeRight] = [] := rfl

end FastLDMI.Audit.Price
