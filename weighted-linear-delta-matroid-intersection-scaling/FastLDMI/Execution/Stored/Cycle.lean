import FastLDMI.Execution.Stored.Round

/-! # Control words never replace the saved entries between search attempts -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K V W T I : Type} {m i n x y N u : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K] {σ : Slate.Solver K}
open Global.Cache Roster
variable [DecidableEq T] [DecidableEq I]
local notation "Ix" => Axes T I
local notation "Ax" => Cache.Aux T I n

open Listing.Demand
variable {P : Cargo T I K → Prop} {Q : Rig.Exposed T I K → Prop}
    {l : Listing.Script (StepArg T I K)} {g : ℕ}

variable {L : Type} {d : Data (Fin m) L} {w : Protocol T I K}
  {x y : Packet T I K} {c : Cap}

theorem one_safe (h : Holds (SafeStep P Q) l) (d : Data (Fin m) L) (c : Cap) (g : ℕ) :
    Holds (SafeStep P Q) (Listing.Demand.one d c g l) :=
  (((Holds.aux.next (.num _)).next .aux).next h).next ((Holds.aux.next (.num _)).next .aux)

theorem fail_safe (P : Cargo T I K → Prop) (Q : Rig.Exposed T I K → Prop)
    (d : Data (Fin m) L) (c : Cap) (g : ℕ) :
    Holds (SafeStep P Q) (failOps d c g) :=
  (Holds.num _).next .aux

theorem Keeps.batch (s : Keeps P Q w)
    (e : Batch w d x c y l) (h : P x.2.2) :
    P y.2.2 ∧ Holds (SafeStep P Q) l := by
  induction e with
  | done go ok =>
    obtain ⟨p,q⟩ := s.response go h
    exact ⟨p,one_safe q _ _ _⟩
  | more go again step tail ih =>
    obtain ⟨p,q⟩ := s.response go h
    obtain ⟨r,t⟩ := ih p
    exact ⟨r,((one_safe q _ _ _).next (fail_safe P Q _ _ _)).next t⟩

theorem Keeps.run (s : Keeps P Q w)
    (e : (Listing.Demand.body w d).run x y l) (h : P x.2.2) :
    P y.2.2 ∧ Holds (SafeStep P Q) l := by
  obtain ⟨u,a,g⟩ := e
  obtain ⟨b,r⟩ := s.batch a h
  rw [g]
  exact ⟨b,(Holds.aux.next r).next .aux⟩

end
end FastLDMI.Saved
