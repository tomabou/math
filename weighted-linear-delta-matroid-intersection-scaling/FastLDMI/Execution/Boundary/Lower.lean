import FastLDMI.Execution.Boundary.Method

/-! # Lower bounds from the method bodies -/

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

/-- A lower bound from a fixed prefix or from an instruction whose
charge is visible even when the input arrays are empty. -/
def minimum {A : Type} : Method m i K A → ℕ
  | .mount _ => 1
  | .grid _ _ => 6
  | .pivot _ _ => 1
  | .update _ _ _ => 1
  | .probe _ _ => 9
  | .search _ _ _ _ _ => 7
  | .price _ _ _ => 7

theorem positive_minimum (k : Method m i K A) : 0 < minimum k := by
  cases k <;> simp only [minimum] <;> decide

structure Ready (p : Bank m i K) : Prop where
  update : ∀ l u w, 0 < (p.high.update l u w).time
  probe : ∀ l u, (run p (.probe l u)).time =
    1 + ((DTree.Root.detect p.cfg.left p.cfg.both l u).cost + 8)

theorem search_lower (p : Bank m i K) (k : Choice) (l : Finset T) (b : T → ℤ)
    (w : I → ℤ) (f : Install.Snapshot T I K) :
    7 ≤ (run p (.search k l b w f)).time := by
  cases k <;> simp only [run,dispatch,Maximum.execute,Service.run,Tier.Request.run,
    Pulse.bind_time,Pulse.ref_time] <;> omega

theorem Ready.lower (h : Ready p) (k : Method m i K A) : minimum k ≤ (run p k).time := by
  cases k with
  | mount x =>
    simp only [minimum,run,Pulse.eval]
    omega
  | grid s j =>
    simp only [minimum,run,Spans.grid,Pulse.bind_time,Pulse.ref_time,Pulse.snd]
    omega
  | pivot a s =>
    simp only [minimum,run,Pulse.invoke_time]
    omega
  | update l u w => exact h.update l u w
  | probe l u =>
    rw [minimum,h.probe]
    omega
  | search k l b w f => exact search_lower p k l b w f
  | price a x y =>
    simp only [minimum,run,Tail.charge,Pulse.bind_time,Pulse.ref_time]
    omega

theorem Ready.positive (h : Ready p) (k : Method m i K A) : 0 < (run p k).time :=
  (positive_minimum k).trans_le (h.lower k)

end
end FastLDMI.Boundary
