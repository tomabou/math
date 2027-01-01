import FastLDMI.Execution.Roster.Tape

/-! # Lossless transcripts and positive primitive or composite charges -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Roster
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K : Type} {m i n x y N u : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "RequestT" => Cache.Rig.Request T I K
local notation "Found" => Cache.Rig.Exposed T I K
local notation "Reply" => Marked.Answer T I
local notation "PageT" => Tier.Tail.Progress T I K
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p} {d : Global.Label m i}

namespace Matches
variable {f : Action m i K}

def many (h : Matches b f) : Listing.ProgramList b ≃ List (Word m i K) where
  toFun q := q.map h.emit
  invFun q := q.map h.link
  left_inv q := by
    change (q.map h.emit).map h.link = q
    rw [List.map_map,show h.link ∘ h.emit = id from funext h.alphabet.left_inv,List.map_id]
  right_inv q := by
    change (q.map h.link).map h.emit = q
    rw [List.map_map,show h.emit ∘ h.link = id from funext h.alphabet.right_inv,List.map_id]

theorem count (h : Matches b f) (l : Listing.ProgramList b) :
    (h.many l).length = l.length := List.length_map h.emit

theorem time (h : Matches b f) (l : Listing.ProgramList b) :
    ((h.many l).map (fee p f)).sum = Listing.time l :=
  congrArg List.sum (h.fee_map l)

theorem positive (h : Matches b f) (l : Listing.ProgramList b)
    (e : ∀ i ∈ l, 0 < i.ticks) : ∀ u ∈ h.many l, 0 < fee p f u := by
  intro u d
  obtain ⟨x,t,rfl⟩ := List.mem_map.mp d
  rw [h.fee_emit]
  exact e x t

end Matches

end
end FastLDMI.Roster
