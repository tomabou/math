import NR15.Flag.BlockSpread
import NR15.Root.Seed

/-! Gather tight contacts in four blocks. The large child contributes
no internal contacts. The table outside the cross is arbitrary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical
open NR53 NR15.Run NR15.Root DNS Finset RangeCheck
open DNS.Spine
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {ι : Type*} {T : ι → ℝ}

abbrev Panel (F : Type) :=
  (Grid F × Mem F) × (Stack × Mem Bool × Mem ℕ) × (Mem ℕ × Mem ℤ × ℤ) × ℕ

namespace Panel
variable {a : ι → Panel F} (x : Panel F)
def base := x.1.1
def pivot := x.1.2
def all := x.2.1.1
def ink := x.2.1.2.1
def home := x.2.1.2.2
def rank := x.2.2.1.1
def wage := x.2.2.1.2.1
def price := x.2.2.1.2.2
def large := x.2.2.2

def side (i : ℕ) := decide (home x i + 1 ≠ large x)
def use (i j : ℕ) :=
  if ink x i = ink x j then 0 else if home x i = home x j then 0 else
    if wage x i + wage x j = 0 then base x i j else 0
def value (i : ℕ) := if price x = wage x i then pivot x i else 0

def black := picked (all x) (ink x)
def aside := picked (all x) (side x)
def extra := picked (all x) (fun i => ink x i && side x i)

abbrev Cut (F : Type) := Panel F × Stack × Stack × Stack
def cut : Cut F := (x,black x,aside x,extra x)
def read (m : Grid F) (v w : Stack) := block v w m (use x)
def slice₁ := read x (fun _ _ => 0) (all x) (extra x)
def slice₂ := read x (slice₁ x) (extra x) (all x)
def slice₃ := read x (slice₂ x) (black x) (aside x)
def slice₄ := read x (slice₃ x) (aside x) (black x)
def seed : Seed F := ((slice₄ x,ink x),home x,all x)
def entry := Stack.spread (all x) (fun _ => 0) (value x)
def code := ((seed x,entry x),rank x,wage x)

abbrev hit (i j : ℕ) := (i ∈ support (aside x) ∧ j ∈ support (black x)) ∨
  (i ∈ support (black x) ∧ j ∈ support (aside x)) ∨
  (i ∈ support (extra x) ∧ j ∈ support (all x)) ∨
  (i ∈ support (all x) ∧ j ∈ support (extra x))

theorem get (i j : ℕ) :
    slice₄ x i j = if hit x i j then use x i j else 0 := by
  simp only [slice₄,slice₃,slice₂,slice₁,read,block_at,hit,ite_or]

end Panel
end NR15.Flag.Numerical
