import FastLDMI.Execution.Boundary.Clock

/-! # The final failed test and every element write of a table loop -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
variable {p : Bank m i K}
variable [Field K] [DecidableEq K]

namespace Same
open Script Scan.Machine.Code
variable {f : B → Script p A} {g : B → Pulse A}

theorem sweep (h : ∀ j, Same (f j) (g j)) (l : List B) :
    elapsed p (Script.sweep f l) = 1 + visits (fun j => (g j).time) l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [Script.sweep,elapsed_append,elapsed_append,elapsed_append,
      ih,(h j).clock,visits]
    simp only [elapsed_cons,elapsed_nil,ticks]
    omega

theorem rows (h : ∀ j, Same (f j) (g j)) (d : Axis B) :
    elapsed p (Script.rows f d) = 4 + visits (fun j => (g j).time) d.indices := by
  rw [Script.rows,elapsed_append,sweep h]
  simp only [elapsed_cons,elapsed_nil,ticks]
  omega

theorem table (d : Axis B) (h : ∀ j, Same (f j) (g j)) :
    Same (Script.table d f) (Pulse.tab d g) :=
  ⟨funext fun j => (h j).val,rows h d⟩

theorem mask [DecidableEq B] (d : Axis B) {f : B → Script p Bool}
    {g : B → Pulse Bool} (h : ∀ j, Same (f j) (g j)) :
    Same (Script.mask d f) (Pulse.mask d g) :=
  ⟨congrArg d.bits (funext fun j => (h j).val),rows h d⟩

end Same

end
end FastLDMI.Boundary
