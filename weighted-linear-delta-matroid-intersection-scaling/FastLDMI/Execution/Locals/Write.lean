import FastLDMI.Execution.Boundary.Clock

/-! # A table pass returns both the array written and the instructions issued

The initial array is arbitrary. Each step writes before advancing,
using one visit to the generator at the current address. The trace
is an observation, never an argument to the next step. -/

open LDMI
namespace FastLDMI.Locals
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry Boundary
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3600
set_option maxHeartbeats 320000

variable {Γ Δ E A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "TreeStore" => Arbor.Store V K
local notation "Snap" => Install.Snapshot T I K
local notation "SceneT" => Scene T I K W
variable {p : Bank m i K}

section Write
variable [DecidableEq B]

def visit (f : B → Script p A) :
    List B → (B → Option A) → (B → Option A) × Tape m i K
  | [], old => (old,[.unit .test])
  | j::js, old =>
    let u := f j
    let v := visit f js (Function.update old j (some u.value))
    (v.1,[.unit .test,.unit .index] ++ u.tape ++ [.unit .write,.unit .advance] ++ v.2)

theorem visit_trace (f : B → Script p A) (xs : List B) (old : B → Option A) :
    (visit f xs old).2 = Script.sweep f xs := by
  induction xs generalizing old with
  | nil => rfl
  | cons j js ih => simp only [visit,Script.sweep,ih]

theorem visit_cell (f : B → Script p A) (xs : List B) (old : B → Option A) (j : B) :
    (visit f xs old).1 j = if j ∈ xs then some (f j).value else old j := by
  induction xs generalizing old with
  | nil => simp [visit]
  | cons h t ih =>
    simp only [visit,ih,List.mem_cons]
    by_cases e : j = h
    · subst j
      simp
    · simp only [e,false_or,Function.update_of_ne e]

def fill (d : Axis B) (f : B → Script p A) (old : B → Option A) :=
  let t := visit f d.indices old
  (t.1,[.unit .setup,.unit .load,.unit .index] ++ t.2)

theorem fill_exact (d : Axis B) (f : B → Script p A) (old : B → Option A) :
    fill d f old =
      let t := Script.table d f
      (fun i => some (t.value i),t.tape) := by
  apply Prod.ext
  · funext j
    exact (visit_cell f d.indices old j).trans (if_pos (d.contains j))
  · simp only [fill,visit_trace]
    rfl

theorem mask_exact (d : Axis B) (f : B → Script p Bool) (old : B → Option Bool) :
    fill d f old =
      let t := Script.mask d f
      (fun i => some (decide (i ∈ t.value)),t.tape) := by
  rw [fill_exact]
  refine Prod.ext ?_ rfl
  funext j
  simp [Script.table,Script.mask,Axis.mem_bits]
end Write

end
end FastLDMI.Locals
