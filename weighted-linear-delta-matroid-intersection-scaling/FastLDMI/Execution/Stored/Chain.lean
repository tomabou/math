import FastLDMI.Execution.Stored.Issue
import FastLDMI.Execution.Console.Output

/-! # From the individual requests to the entire controller transcript -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {K : Type} {m i : ℕ}
variable [Field K]
open Global.Cache Roster
variable {P : Cargo (Tips m i) (Fin i) K → Prop} {Q : Cache.Rig.Exposed (Tips m i) (Fin i) K → Prop}

variable [DecidableEq K] {p : Bank m i K} {b : Book p} {f : Roster.Action m i K}

variable {Γ Δ Θ A B C : Type} {h : Matches b f} {l k : Listing.ProgramList b}
open Boundary (Script Tape)
local notation "Rows" => Tips m i
local notation "Cols" => Fin i
local notation "MemT" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "H" => HeapTree (Entry.Code.width m i) m
local notation "Req" => Request Rows (Fin m)

def SafeRequests (P : Cargo Rows Cols K → Prop)
    (u : List (Console.Activity m i K)) :=
  ∀ t r c s, Console.Activity.command t r c s ∈ u → SafePage P r

theorem activity (a : Stable b P Q) (h : Matches b f) {d : 0 < m}
    {u : Console.Activity m i K} (g : SafeRequests P [u]) (r : u.Run b d l) :
    Covered h P Q l := by
  cases u with
  | one j =>
    intro w e
    rw [show l = _ from r] at e
    rw [List.mem_singleton.mp e]
    exact True.intro
  | mount z y =>
    have c : Honors h P Q (Console.start d) z := Honors.basic rfl
    exact c a y l r
  | tree x y =>
    have c : Honors h P Q Console.forest x := Honors.basic rfl
    exact c a y l r
  | result x y =>
    have c : Honors h P Q Console.bits x := Honors.basic rfl
    exact c a y l r
  | command t x c y =>
    exact Honors.command (h:=h) t x c (g t x c y List.mem_cons_self) a y l r

theorem series (a : Stable b P Q) (h : Matches b f) {d : 0 < m}
    {u : List (Console.Activity m i K)}
    (g : SafeRequests P u) (w : Console.Series b d u l) :
    Covered h P Q l := by
  induction w with
  | nil => intro t e; cases e
  | cons f z ih =>
    refine (activity a h ?_ f).next (ih ?_)
    · intro t r c s ht
      exact g t r c s (List.mem_cons.mpr (.inl (List.mem_singleton.mp ht)))
    · intro t r c s ht
      exact g t r c s (List.mem_cons_of_mem _ ht)

end
end FastLDMI.Saved
