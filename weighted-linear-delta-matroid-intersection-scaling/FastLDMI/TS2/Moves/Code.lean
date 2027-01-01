import FastLDMI.TS2.Leaf.Action
import FastLDMI.TS2.Loom.Request

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Moves

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D U F : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

inductive Move (a : ℕ) where
  | leaf {n : ℕ} (ρ : Fin n → Fin a) (k : Fin n)
  | node {n m : ℕ} (p : Physical.Place a n m)

abbrev Job (a : ℕ) (K : Type) := Clock.Job (Move a) a K
abbrev Queue (a : ℕ) (K : Type) := Clock.Queue (Move a) a K
abbrev package (a : ℕ) (K : Type) := Write.Package a K

def op (o : Local.Desk K) (mode : Bool) : Clock.Machine (Move a) (State a K) a K
  | .leaf ρ k, _, z => Leaf.action ρ k z
  | .node p, Y, z => Branch.action o mode p Y z

def fee (E l : ℕ) := 5000*E*l

abbrev Run (o : Local.Desk K) (mode : Bool) (E : ℕ) (Y : Queue a K) (z y : State a K) :=
  Clock.Trace (op o mode) State.grade Y z y (fee E (Clock.mass Y))

abbrev Step (o : Local.Desk K) (mode : Bool) (E : ℕ) (Q : Job a K) (z y : State a K) :=
  Clock.Single (op o mode) State.grade Q z y (fee E (Clock.load Q))

theorem cons {Q : Job a K} {Y : Queue a K}
    (u : Step o mode E Q z₀ z) (v : Run o mode E Y z y) :
    Run o mode E (Q::Y) z₀ y := by
  exact .cons u v (by simp only [Clock.mass_cons,fee,mul_add,le_refl])

theorem append {Y Z : Queue a K} (u : Run o mode E Y z₀ z) (v : Run o mode E Z z y) :
    Run o mode E (Y++Z) z₀ y := by
  unfold Run
  rw [Clock.mass_append,fee,mul_add]
  exact u.append v

def Single (d : Fin a → V) (γ : V → Fin a) (mode : Bool) (P : Input V K)
    (C : V → Prop) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (o : Local.Desk K) (E : ℕ) (z : State a K) (Q : Job a K) :=
  ∃ y, Kept d C z y ∧ Solved mode P C h q L (snap d γ y) ∧ Step o mode E Q z y

def sprout (ρ : Fin n → Fin a) (k : Fin n) : Job a K := (.leaf ρ k,[])
def fork (p : Physical.Place a n m) (d : Fin a → V) (x : Bed V K) (h : V) (φ : V → K) :
    Job a K := (.node p,Probe.raw p d x h φ)

theorem leaf_load (ρ : Fin n → Fin a) (k : Fin n) : Clock.load (sprout (K:=K) ρ k) = 8 := rfl

theorem fork_load (p : Physical.Place a n m) (d : Fin a → V) (x : Bed V K)
    (h : V) (φ : V → K) : Clock.load (fork p d x h φ) = 8*(m+2) := by
  simp [Clock.load,fork,Probe.raw]

end Moves

end
end FastLDMI.TS2
