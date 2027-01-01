import FastLDMI.Execution.Roster.Job

/-! # Unique block boundaries for the internal stream of service calls -/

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
open Listing Numeric.Machine
variable {U F L R : Type}

/-- Each upper operation is expanded into a stream. For that stream
the cuts in the independent alphabet are unique, even if only the
boundary prices and the complete list of words are supplied. -/
def Layout (p : Bank m i K) (f : Action m i K) (w : List Piece)
    (q : List (Word m i K)) :=
  ∃ v, Boundary.Replay p w v ∧
    ∃ parts, List.Forall₂ (Corresponds p f) v parts ∧
      q = parts.flatten ∧ parts.map (spend p f) = v.map (Boundary.cost p) ∧
      ∀ u : List (List (Word m i K)), q = u.flatten →
        u.map (spend p f) = v.map (Boundary.cost p) → u = parts

theorem Matches.layout {f : Action m i K} (h : Matches b f) (s : Standard b)
    {w : List Piece} {q : ProgramList b} (e : Wires.Aligned b w q)
    (pos : ∀ x ∈ q, 0 < x.ticks) : Layout p f w (h.many q) := by
  obtain ⟨v,r,ls,a,d,_,k,_⟩ := e.detailed.blocks
  have eq := (congrArg h.many d).trans (h.flatten ls)
  have ct := (h.costs ls).trans k
  refine ⟨v,r,ls.map h.many,h.allBlocks s a,eq,ct,?_⟩
  intro u l t
  exact (h.partition q pos ls d _ k).unique ⟨l,t⟩ ⟨eq,ct⟩

end
end FastLDMI.Roster
