import FastLDMI.Gate.Console.Filter

open Matrix LDMI LDMI.Check
namespace FastLDMI.Gate.Control
open CallTree Global Subcalls Numeric Numeric.Machine Numeric.Entry Console
open Listing (atLabel ProgramList)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 430000

variable {Γ A B K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "Pg" => Raw.Page m i K
variable {p : Bank m i K}
variable [Field K] [DecidableEq K] {b : Book p}

variable {R : (Fin i → ℤ) → Global.Packet (Tips m i) (Fin i) K → Prop}
    {W : Listing.Instruction b → Prop}

theorem Law.routine (s : Law b R W) (r : Routine m i K Γ A)
    (safe : isolated r) {x : Γ} {y : A} {q : ProgramList b} (e : r.Run b x y q) :
    Holds W q := by
  induction r generalizing q with
  | compute a => exact s.read e
  | service g a =>
    obtain ⟨_,_,_,read,call,rfl⟩ := e
    exact (((s.read read).append (s.event .jump)).append
      (s.gate g safe x call)).append (s.event .jump)
  | arithmetic c a =>
    obtain ⟨_,_,v,read,_,_,rfl⟩ := e
    exact ((s.read read).append (s.event .jump)).append (s.events v.events)
  | bind a c ia ic =>
    obtain ⟨_,_,_,u,v,rfl⟩ := e
    obtain ⟨sa,sc⟩ := Bool.and_eq_true _ _ |>.mp safe
    exact ((ia sa u).append (s.event .store)).append (ic sc v)
  | choose z a c ia ic =>
    obtain ⟨l,h,rfl⟩ := e
    obtain ⟨sa,sc⟩ := Bool.and_eq_true _ _ |>.mp safe
    refine (s.events [.load,.branch]).append ?_
    split at h
    · exact ia sa h
    · exact ic sc h
  | decode z c ic =>
    obtain ⟨_,_,_,h,rfl⟩ := e
    exact (s.events [.tag,.branch,.load]).append (ic safe h)

end
end FastLDMI.Gate.Control
