import FastLDMI.Execution.Roster.Inspect
import FastLDMI.Execution.Roster.Fits

/-! # Classification by the script actually executed -/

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

/-- Check the shape against the full body of a service, uniformly in
the request, the reply and the measured input script. -/
def Complies (D : ℕ) (z : Listing.Label i) (c : Listing.Body A B)
    (f : c.Arg → Phase) :=
  ∀ x y u, c.run x y u → Fits D z (trace f u) (guards u)

def Permitted (m : ℕ) (K : Type) (D : ℕ) (z : Listing.Label i) (s : Listing.Slot) :=
  ∃ e : s.body.Arg = Operand (m:=m) (K:=K) z,
    Complies D z s.body (fun x => phase z (cast e x))

def Standard (b : Book p) := ∀ z, Permitted m K p.power z (atLabel b z)

theorem atom (D : ℕ) (z : Listing.Label i) (f : A → Pulse B)
    (h : Fits D z [.atom] 0) :
    Complies D z (Listing.expr f) (fun _ => .atom) := by
  intro x y u e
  rw [show u = input x from e.2]
  exact h

theorem decodeAtom (D : ℕ) (z : Listing.Label i) (f : A → Pulse (Option B))
    (h : Fits D z [.atom] 0) :
    Complies D z (Listing.decode f) (fun _ => .atom) := by
  intro x y u e
  rw [show u = input x from e.2]
  exact h

theorem stamped (D : ℕ) (z : Listing.Label i) (setup : Pulse U) (f : A → Pulse B)
    (h : Fits D z [.setup,.atom] 1) :
    Complies D z (Listing.bind setup (Listing.expr f)) (first (fun _ => .atom)) := by
  intro x y u e
  obtain ⟨l,hl,hu⟩ := e
  rw [hu,show l = input x from hl.2]
  exact h

end
end FastLDMI.Roster
