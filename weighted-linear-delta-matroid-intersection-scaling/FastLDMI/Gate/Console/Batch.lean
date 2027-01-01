import FastLDMI.Gate.Console.Routine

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

/-- Decoding the page gives exactly the extra field supplied in the batch
hypothesis. The service source pairs that field with the same page's memory. -/
theorem Law.batch_run (s : Law b R W) (a : Arg m i K Γ Pg) (x : Γ)
    {y : Pg} {q : ProgramList b}
    (ok : ∃ u, (a.val x).extra = some u ∧ R (a.val x).digits ((a.val x).mem,u))
    (e : (Console.batch a).Run b x y q) : Holds W q := by
  obtain ⟨u,hu,ok⟩ := ok
  obtain ⟨v,_,d,g,rfl⟩ := e
  have dv : (a.val x).extra = some v := d
  have hv : v = u := Option.some.inj (dv.symm.trans hu)
  subst v
  obtain ⟨_,_,_,j,k,rfl⟩ := g
  obtain ⟨src,_,_,read,call,rfl⟩ := j
  have hs : src = ((a.val x).mem,u) := read_value read
  subst src
  have hj := s.batch (a.val x).digits ((a.val x).mem,u) _ _ ok call
  have left := (((s.read read).append (s.event .jump)).append hj).append (s.event .jump)
  exact (s.events [.tag,.branch,.load]).append ((left.append (s.event .store)).append (s.read k))

end
end FastLDMI.Gate.Control
