import FastLDMI.Execution.Roster.Ratio
import FastLDMI.Execution.Roster.Layout

/-! # Exact payment of services and the total cost of loop controls -/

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

/-- A positive lower bound on emitted work, and the actual costs
split according to whether the word executes a phase or its driver. -/
def Census (D : ℕ) (f : Action m i K) (js : List Job) (v : List (Word m i K)) :=
  js.length ≤ countPhases v ∧ countControls v ≤ loadFactor D * countPhases v ∧
  countControls v + pay f v = (js.map Job.ticks).sum

theorem Corresponds.census {f : Action m i K} {e : Boundary.Op m i K}
    {l : List (Word m i K)} (h : Corresponds p f e l) :
    Census p.power f ([e].filterMap Boundary.call) l := by
  cases e with
  | basic x =>
    rw [show l = [.outer x] from h]
    exact ⟨Nat.le_refl _,Nat.zero_le _,rfl⟩
  | instruction x =>
    rw [show l = [.line x] from h]
    exact ⟨Nat.le_refl _,Nat.zero_le _,rfl⟩
  | service j =>
    obtain ⟨⟨z,h,_⟩,t⟩ := h
    exact ⟨List.length_pos_iff.mpr h.2.nonempty,h.2.ratio,
      t.symm.trans (Nat.add_zero _).symm⟩

theorem Census.append {j k : List Job} {l v : List (Word m i K)} {D : ℕ} {f : Action m i K}
    (u : Census D f j l) (w : Census D f k v) : Census D f (j ++ k) (l ++ v) := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨e,g,h⟩ := w
  rw [Census,List.length_append,phases_add,controls_add,pay_add,Nat.mul_add,
    List.map_append,List.sum_append]
  exact ⟨Nat.add_le_add a e,Nat.add_le_add b g,by omega⟩

theorem Layout.census {f : Action m i K} {q : List (Word m i K)} {w : List Piece}
    (e : Layout p f w q) : Census p.power f (jobs w) q := by
  suffices ∀ v ls, List.Forall₂ (Corresponds p f) v ls →
      Census p.power f (v.filterMap Boundary.call) ls.flatten by
    obtain ⟨v,r,ls,h,g,_⟩ := e
    rw [← r.projections.1,g]
    exact this v ls h
  intro v ls h
  induction h with
  | nil => exact ⟨Nat.le_refl _,Nat.zero_le _,rfl⟩
  | @cons x l u t a _ ih =>
    rw [show x :: u = [x] ++ u from rfl,List.filterMap_append,List.flatten_cons]
    exact a.census.append ih

end
end FastLDMI.Roster
