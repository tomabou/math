import FastLDMI.Execution.Roster.Segments

/-! # The sequence of job prices alone determines the cut positions -/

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

def Calls (p : Bank m i K) (f : Action m i K) (w : List Piece)
    (q : List (Word m i K)) :=
  ∃ ls : List (List (Word m i K)),
    List.Forall₂ (fun j u => Corresponds p f (.service j) u) (jobs w) ls ∧
    services q = ls.flatten ∧ ls.map (spend p f) = (jobs w).map Job.ticks ∧
    ∀ v : List (List (Word m i K)), services q = v.flatten →
      v.map (spend p f) = (jobs w).map Job.ticks → v = ls

theorem Matches.calls {f : Action m i K} (h : Matches b f) (s : Standard b)
    {w : List Piece} {q : ProgramList b} (e : Wires.Aligned b w q)
    (pos : ∀ x ∈ q, 0 < x.ticks) : Calls p f w (h.many q) := by
  obtain ⟨ss,t,g⟩ := (Wires.aligned_iff.mp e).ordered
  obtain ⟨r,u⟩ := h.runs s t
  have a : internal q = (ss.map Segment.words).flatten := by rw [g,List.flatMap_def]
  have eq := (congrArg h.many a).trans (h.flatten _)
  have ct := (h.costs (ss.map Segment.words)).trans u
  have ip : ∀ x ∈ internal q, 0 < x.ticks :=
    fun x hx => pos x (List.mem_filter.mp hx).1
  rw [Calls,h.filtered]
  refine ⟨_,r,eq,ct,?_⟩
  intro v l k
  exact (h.partition (internal q) ip _ a _ u).unique ⟨l,k⟩ ⟨eq,ct⟩

end
end FastLDMI.Roster
