import NR15.Flag.LoomBill
import NR15.Flag.DyadPay

/-! Numerical lane for one whole interval of time. The local
port and multiplier are known at each target and time. For a target
block, detect whether a port is constant there and differs somewhere
on the parent block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
abbrev Op (F : Type) := ℕ × F
abbrev Board (F : Type) := (ℕ × ℕ × ℕ) × Grid (Op F) × Mem (Grid F) × Mem ℕ
abbrev Group (F : Type) := Board F × Span

def rows (x : Board F) := x.1.1
def cols (x : Board F) := x.1.2.1
def steps (x : Board F) := x.1.2.2
def op (x : Board F) (t i : ℕ) := x.2.1 t i
def value (x : Board F) (t i j : ℕ) := (op x t i).2 * x.2.2.1 t (x.2.2.2 j) (op x t i).1

def width (y : Group F) := y.2.1
def index (y : Group F) := y.2.2
def first (y : Group F) := width y * index y
def base (y : Group F) (t : ℕ) := (op y.1 t (first y)).1

def equal (x : Board F) (t k i : ℕ) := i < rows x ∧ (op x t i).1 = k
def fits (y : Group F) (t : ℕ) :=
  Chosen (equal y.1 t (base y t)) (width y) (index y)

def test (x : Board F) (t k : ℕ) (s : Span) :=
  scan true fun i a =>
    let j := s.1*s.2+i
    a && decide (j < rows x) && decide ((op x t j).1 = k)

def use (y : Group F) (t : ℕ) :=
  test y.1 t (base y t) y.2 (width y) &&
    !(test y.1 t (base y t) (larger y.2) (2*width y))

def lives (x : Board F) (t : ℕ) : Life :=
  (rows x,fun i k => decide ((op x t i).1 = k))

variable {x : Board F} {y : Group F}
theorem use_iff : use y t = true ↔ fits y t := by
  have e (k : ℕ) : alive (lives y.1 t) k = equal y.1 t k := by
    ext i
    simp [alive,lives,equal]
  change selected (lives y.1 t,y.2,base y t) = true ↔ _
  rw [selected_iff,e]
  rfl

theorem at_point (v : Inside (width y) (index y) i) :
    fits y t ↔ Chosen (equal y.1 t (op y.1 t i).1) (width y) (index y) := by
  have h : 0 < width y := by
    unfold Inside at v
    by_contra! w
    rw [show width y = 0 from by omega] at v
    simp at v
  unfold fits
  constructor
  · intro p
    rw [(p.1 i v).2]
    exact p
  intro p
  have g : base y t = _ := (p.1 _ (begins h)).2
  rwa [g]

end NR15.Flag.Loom
