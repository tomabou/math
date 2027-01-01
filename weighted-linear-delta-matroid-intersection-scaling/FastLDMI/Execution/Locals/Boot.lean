import FastLDMI.Execution.Locals.Page
import FastLDMI.Execution.Locals.Tables
import FastLDMI.Execution.Boundary.Boot

/-! # The initial page from the launch data, the mount and the distance grid -/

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
variable [Field K] [DecidableEq K]

def initMemory (s : Source m i K Γ (Entry.Seed m i K))
    (l : Source m i K Γ (ℤ))
    (u : Source m i K Γ (TreeStore)) :
    Plan m i K Γ (Mem) :=
  .bind (.selectLeft <|
    .read (.flag true)) <|  -- active
  .bind (terminal (.old s)) <|  -- b
  .bind (.right <|
    .seal (.mark (.back3 l))) <|  -- marks
  .bind (.selectRight <|
    .read (.flag false)) <|  -- o
  .bind (.selectRight <|
    .read (.flag true)) <|  -- v
  .bind (.seal (.initial (.old .last) .last)) <|  -- h
  .bind (.seal (.fresh .last (.back6 u))) <|  -- f
  .seal (.memory (.back6 .last) (.back5 .last) (.back4 .last) .last)

theorem initMemory_eq (p : Bank m i K) (ρ : Γ)
    (s : Source m i K Γ (Entry.Seed m i K)) (l : Source m i K Γ (ℤ)) (u : Source m i K Γ (TreeStore)) :
    Plan.eval p (initMemory s l u) ρ =
      Boundary.fill p (s.val p ρ) (l.val p ρ) (u.val p ρ) := by
  rfl

def boot (h : 0 < m) (q : Source m i K Γ (CallTree.Launch m i K)) :
    Plan m i K Γ (Pg) :=
  .bind (.read (.left q)) <|  -- s
  .bind (.read (.right (.old q))) <|  -- payment
  .bind (.read (.left .last)) <|  -- l
  .bind (.read (.right (.old .last))) <|  -- c
  .bind (.read (.collect (.field .seedMat (.back3 .last)))) <|  -- a
  .bind (.read (.collect (.field .seedPrices (.back4 .last)))) <|  -- b
  .bind (.read (.pair (.old .last) .last)) <|  -- t
  .bind (.invoke (.mount .last)) <|  -- u
  .bind (.invoke (.grid h (.back7 .last))) <|  -- d
  .bind (initMemory (.back8 .last) (.back6 .last) (.old .last)) <|  -- x
  .bind (decode (.back7 .last) (.back6 .last)) <|  -- y
  page (.back6 .last) .last (.back2 .last) (.old .last) .absent .absent .absent

theorem boot_eq (p : Bank m i K) (ρ : Γ)
    (h : 0 < m) (q : Source m i K Γ (CallTree.Launch m i K)) :
    Plan.eval p (boot h q) ρ =
      Boundary.boot p h (q.val p ρ) := by
  rfl

end
end FastLDMI.Locals
