import FastLDMI.Execution.Stored.Gate

/-! # Preservation through actual branches and binding of routine results -/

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

def Honors (h : Matches b f) (P : Cargo Rows Cols K → Prop)
    (Q : Rig.Exposed Rows Cols K → Prop) (a : Console.Routine m i K Γ A) (x : Γ) :=
  Stable b P Q → ∀ y l, a.Run b x y l → Covered h P Q l

namespace Honors
open Console (Routine event)
variable {x : Γ} {a : Console.Input m i K Γ A}

theorem compute (u : Allowed P p a x) : Honors h P Q (.compute a) x := by
  intro _ _ _ r
  exact u.read r

theorem arithmetic {c : Console.Arithmetic m i A B} (u : Allowed P p a x) :
    Honors h P Q (.arithmetic c a) x := by
  intro _ _ _ r
  obtain ⟨w,s,t,g,_,_,e⟩ := r
  rw [e]
  exact ((u.read g).next (.mark _)).next (.events _)

theorem service {g : Console.Gate m i K Γ A B} (u : Allowed P p a x)
    (v : ∀ j l, a.Read b x j l → Pass P g j) :
    Honors h P Q (.service g a) x := by
  intro d _ _ r
  obtain ⟨w,s,t,c,k,e⟩ := r
  rw [e]
  exact (((u.read c).next (.mark _)).next (d.gate h (v _ _ c) k)).next (.mark _)

theorem bind {r : Routine m i K Γ A} {s : Routine m i K (Γ × A) B}
    (a : Honors h P Q r x) (c : ∀ w t, r.Run b x w t → Honors h P Q s (x,w)) :
    Honors h P Q (.bind r s) x := by
  intro d y l e
  obtain ⟨w,t,v,g,k,j⟩ := e
  rw [j]
  exact ((a d w t g).next (.mark _)).next (c w t g d y v k)

theorem choose {r s : Routine m i K Γ A} {g : Console.Arg m i K Γ Bool}
    (a : Honors h P Q r x) (c : Honors h P Q s x) : Honors h P Q (.choose g r s) x := by
  intro d y l e
  obtain ⟨t,w,u⟩ := e
  rw [u]
  refine (Covered.events [.load,.branch]).next ?_
  split at w
  · exact a d _ _ w
  exact c d _ _ w

theorem decode {s : Routine m i K (Γ × A) B} {g : Console.Arg m i K Γ (Option A)}
    (c : ∀ j, g.val x = some j → Honors h P Q s (x,j)) :
    Honors h P Q (.decode g s) x := by
  intro d y l e
  obtain ⟨j,t,w,u,v⟩ := e
  rw [v]
  exact (Covered.events [.tag,.branch,.load]).next (c j w d _ _ u)
end Honors

end
end FastLDMI.Saved
