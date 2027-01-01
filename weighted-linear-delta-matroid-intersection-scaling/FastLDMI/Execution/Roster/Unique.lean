import FastLDMI.Execution.Roster.Reading

/-! # The observed service segment identifies its source address -/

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

theorem Fits.nonempty {D c : ℕ} {z : Listing.Label i} {u : List Phase}
    (h : Fits D z u c) : u ≠ [] := by
  cases z with
  | prepare _ =>
    obtain ⟨k,a,_⟩ := h
    rw [a]
    exact List.cons_ne_nil _ _
  | batch _ =>
    obtain ⟨k,a,_⟩ := h
    rw [a]
    exact List.cons_ne_nil _ _
  | _ =>
    rw [h.1]
    exact List.cons_ne_nil _ _

theorem Complete.unique {D : ℕ} {z t : Listing.Label i} {v : List (Word m i K)}
    (e : Complete D z v) (g : Complete D t v) : z = t := by
  obtain ⟨_,h⟩ := List.exists_mem_of_ne_nil _ e.2.nonempty
  obtain ⟨u,k,b⟩ := List.mem_filterMap.mp h
  cases u with
  | service j x => exact (show j = z from e.1 _ k).symm.trans (g.1 _ k)
  | _ => cases b

end
end FastLDMI.Roster
