import FastLDMI.Execution.Locals.Frame

/-! # The ordered list of local executions and exact durations at the upper interface -/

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
variable {w : List Piece} {v : Stream m i K} {us : List (Stream m i K)}

theorem grouped (h : List.Forall₂ (Frame p) w us) :
    Replay p w us.flatten ∧ us.map (Boundary.total p) = w.map Piece.ticks := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | cons d _ ih =>
    exact ⟨.cons (frame_iff.mp d) ih.1,by rw [List.map_cons,List.map_cons,d.clock,ih.2]⟩

theorem split (h : Replay p w v) :
    ∃ us, List.Forall₂ (Frame p) w us ∧ v = us.flatten := by
  induction h with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons e l s t a d ih =>
    obtain ⟨us,b,rfl⟩ := ih
    exact ⟨s::us,.cons (frame_iff.mpr a) b,rfl⟩

def Trace (p : Bank m i K) (w : List Piece) (v : Stream m i K) :=
  ∃ us, List.Forall₂ (Frame p) w us ∧ v = us.flatten ∧ us.length = w.length ∧
    us.map (Boundary.total p) = w.map Piece.ticks ∧
    (us.map (Boundary.total p)).sum = duration w

theorem trace_iff : Trace p w v ↔ Replay p w v := by
  constructor
  · rintro ⟨us,b,rfl,_⟩
    exact (grouped b).1
  · intro h
    obtain ⟨us,b,rfl⟩ := split h
    have e := (grouped b).2
    exact ⟨us,b,rfl,b.length_eq.symm,e,congrArg List.sum e⟩

end
end FastLDMI.Locals
