import FastLDMI.Movement.Raise
import FastLDMI.Movement.High
import FastLDMI.Execution.Roster.Select

/-! # Correspondence at each typed service entry -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Movement
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Roster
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

open Tier.Emit
variable {g : Hardware}

/-- Equality here includes the dependent result type. The proof is a
statement about the two interpreters, never a comparison in the program. -/
def answer (x : Payment) : Σ U : Type, U := ⟨x.1,x.2.val⟩

structure Improves (p q : Payment) : Prop where
  value : answer p = answer q
  cost : p.2.time ≤ q.2.time
  positive : 0 < q.2.time → 0 < p.2.time

theorem self (p : Payment) : Improves p p := ⟨rfl,le_rfl,id⟩

theorem same {p q : Payment} (e : p = q) : Improves p q := e ▸ self p

theorem compatible {a b : MM.Result A} (v : a.value = b.value) (c : a.cost ≤ b.cost) :
    Improves ⟨A,Pulse.invoke a⟩ ⟨A,Pulse.invoke b⟩ :=
  ⟨congrArg (fun x : A => (⟨A,x⟩ : Σ U : Type, U)) v,Nat.add_le_add_left c _,
    fun _ => Nat.add_pos_left Nat.one_pos _⟩

def Coverage (f g : Roster.Action m i K) : Prop :=
  ∀ z x, Improves (f z x) (g z x)

end
end FastLDMI.Movement
