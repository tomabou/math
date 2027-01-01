import FastLDMI.Gate.Console.Batch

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

local notation "H" => HeapTree (Entry.Code.width m i) m
local notation "Req" => Request T (Fin m)

theorem regular (a : Req) (ne : a ≠ .batch) :
    isolated (Console.body (m:=m) (i:=i) (K:=K) (unpack a).1) := by
  cases a <;> first | rfl | exact (ne rfl).elim

theorem Law.issue (s : Law b R W) (t : H) (r : Pg) (a : Req) {y : Pg}
    {q : ProgramList b}
    (e : Console.issue b t r a y q)
    (ok : a = .batch → ∃ u, r.extra = some u ∧ R r.digits (r.mem,u)) : Holds W q := by
  by_cases ha : a = .batch
  · subst a
    obtain ⟨z,_,_,f,g,rfl⟩ := e
    have hz : z = r := read_value f
    subst z
    exact ((s.read f).append (s.event .store)).append
      (s.batch_run .last (((t,r),()),r) (ok rfl) g)
  · exact s.routine _ (regular a ha) e

end
end FastLDMI.Gate.Control
