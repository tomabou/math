import FastLDMI.Execution.Roster.Transport

/-! # Recovering block boundaries from the measured instruction stream -/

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

def spend (p : Bank m i K) (f : Action m i K) (u : List (Word m i K)) : ℕ :=
  (u.map (fee p f)).sum

namespace Matches
variable {f : Action m i K}

theorem flatten (h : Matches b f) (u : List (Listing.ProgramList b)) :
    h.many u.flatten = (u.map h.many).flatten := List.map_flatten

theorem split (h : Matches b f) (u : List (List (Word m i K))) :
    h.many.symm u.flatten = (u.map h.many.symm).flatten := List.map_flatten

theorem costs (h : Matches b f) (u : List (Listing.ProgramList b)) :
    (u.map h.many).map (spend p f) = u.map Listing.time := by
  rw [List.map_map]
  exact List.map_inj_left.mpr (fun q _ => h.time q)

theorem restore (h : Matches b f) (u : List (List (Word m i K))) :
    (u.map h.many.symm).map h.many = u := by
  rw [List.map_map,show h.many ∘ h.many.symm = id from funext h.many.right_inv,List.map_id]

/-- Neither semantics nor provenance data is needed to identify the
cut positions. Equality of the totals for each block suffices. -/
theorem partition (h : Matches b f) (q : Listing.ProgramList b)
    (pos : ∀ u ∈ q, 0 < u.ticks) (u : List (Listing.ProgramList b))
    (e : q = u.flatten) (t : List ℕ) (k : u.map Listing.time = t) :
    ∃! v : List (List (Word m i K)),
      h.many q = v.flatten ∧ v.map (spend p f) = t := by
  refine ⟨u.map h.many,⟨(congrArg h.many e).trans (h.flatten u),(h.costs u).trans k⟩,?_⟩
  rintro v ⟨h₁,h₂⟩
  have a : (v.map h.many.symm).flatten = q := by
    rw [← h.split,← h₁,Equiv.symm_apply_apply]
  have x := h.costs (v.map h.many.symm)
  rw [h.restore,h₂] at x
  have g := Wires.same_cuts (v:=u) (a.symm ▸ pos) (a.trans e) (x.symm.trans k.symm)
  exact (h.restore v).symm.trans (congrArg (List.map h.many) g)

end Matches

end
end FastLDMI.Roster
