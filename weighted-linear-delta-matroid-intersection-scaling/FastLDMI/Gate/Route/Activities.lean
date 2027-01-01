import FastLDMI.Gate.Route.Forest
import FastLDMI.Execution.Console.Output

/-! # Raw activities, with their original input, output and ordering -/

namespace FastLDMI.Gate.Route
open CallTree Global Numeric Numeric.Entry Envelope Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] {n x y m i : ℕ}
    {h : 0 < m}

def RunsAt (q : Bank m i K) : Console.Activity m i K → Prop
  | .command b x a y => ∃ k, Global.execute q b x a y k
  | _ => True

theorem interface {q : Bank m i K} (e : Leaf (Raw.storage h q) (Raw.machine q)) :
    RunsAt q (Console.interface (h:=h) (p:=q) e) := by
  cases e with
  | engine i =>
    cases i with
    | command c => exact ⟨c.ticks,c.run⟩
    | instruction => trivial
  | entry u => cases u <;> trivial
  | _ => trivial

variable {q p : Bank m (labels n x y) K}

theorem runs (f : Forest (Raw.package n x y h q)) :
    ∀ a ∈ Console.activities (h:=h) (k:=q) f, RunsAt q a := by
  intro a e
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp e
  cases z with
  | nested u => exact interface u
  | _ => trivial

/-- Two controllers for the same public program shape may choose different
upper and movement procedures. Their raw storage and numeric settings
are definitionally unchanged. -/
def edit (q p : Bank m i K) : Bank m i K :=
  {q with high := p.high, motion := p.motion}

variable (d : Widen (Raw.machine q) (Raw.machine (edit q p)).op)

theorem step (z : Bottom (Raw.package n x y h q)) :
    Console.step (h:=h) (k:=edit q p) (n:=n) (x:=x) (y:=y)
      (ground (v:=Raw.package n x y h q) d z) =
    Console.step (h:=h) (k:=q) (n:=n) (x:=x) (y:=y) z := by
  cases z with
  | reduction | scaling => rfl
  | nested a =>
    cases a with
    | engine i => cases i <;> rfl
    | entry e => cases e <;> rfl
    | _ => rfl

theorem activities (f : Forest (Raw.package n x y h q)) :
    Console.activities (h:=h) (k:=edit q p) (n:=n) (x:=x) (y:=y)
      (forest (v:=Raw.package n x y h q) d f) =
    Console.activities (h:=h) (k:=q) (n:=n) (x:=x) (y:=y) f := by
  unfold Console.activities
  rw [issued,List.map_map]
  apply List.map_congr_left
  intro z _
  exact step d z

end

end FastLDMI.Gate.Route
