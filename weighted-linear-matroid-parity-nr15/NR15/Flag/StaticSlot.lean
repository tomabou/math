import NR15.Flag.OrderedResponseGrid
import NR15.Flag.StaticSwitchCost
import NR15.Flag.StaticBlocks
import NR15.Flag.StaticBook

/-! Mask intervals assigned to the other color. A nontrivial
multiplier always keeps its original reference wire. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Roster
open NR53 NR15.Root.Flag
variable {F : Type} [Field F] [DecidableEq F]
    {i j : ℕ} {x : Board F} {d : Bool}

def black (x : Board F) (j : ℕ) : Bool :=
  Wires.palette x.1.1.2.1.1 (Wires.unit x.1.1.2.1 (lead x j))

def phase (x : Board F) (d : Bool) (i : ℕ) :=
  if (!d || black x (slot x i)) then x.2.2.1 i else 0

def op (x : Board F) (d : Bool) (i : ℕ) : Loom.Op F :=
  (wire x (phase x d i - 1),weight x i)

theorem phase_iff : phase x d i = j+1 ↔ x.2.2.1 i = j+1 ∧
    (d = false ∨ black x j = true) := by
  unfold phase
  simp only [Bool.or_eq_true,Bool.not_eq_true']
  split
  next b =>
    exact ⟨fun a => ⟨a,by simpa only [slot,a,Nat.add_sub_cancel] using b⟩,And.left⟩
  next b =>
    exact ⟨by omega,fun a => (b (by rw [slot,a.1,Nat.add_sub_cancel]; exact a.2)).elim⟩

variable {X : Type} {a : X → Board F} {b : X → Bool} {k : X → ℕ}

theorem op_cost (p : Fixed F a) (q : Fixed F b) (r : Fixed F k) :
    Fixed F (fun x => op (a x) (b x) (k x)) := by
  unfold op phase black slot weight wire lead name Wires.pointer Wires.palette Wires.unit
  circuit

end NR15.Flag.Roster

