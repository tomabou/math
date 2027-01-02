import NR15.Root.ConsumptionPaced
import NR15.Flag.EpochProgram
import NR15.Crest.Revise

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {c : ℕ}
variable (t : Stage F)

def wide := 1048576*(t.pairs+t.rows+1)
def high := 1048576*(t.rows+1)
def h₀ := Study.radius t
def stretch := 2097152*logFactor t.rows
def size : Size := (wide t*(stretch t)^2,high t*(stretch t)^2,h₀ t*stretch t)
def maxClock := h₀ t*(1048576*logFactor t.rows)
def threshold (j : ℕ) := h₀ t + j

theorem radius_le {j} (a : j ≤ maxClock t) : threshold t j ≤ radius (size t) := by
  change h₀ t + j ≤ h₀ t * (2097152*logFactor t.rows)
  have k := Nat.mul_le_mul_left (h₀ t) (logFactor_pos t.rows)
  unfold maxClock at a
  rw [mul_left_comm] at a ⊢
  omega

theorem h₀_pos : 1 ≤ h₀ t := Nat.succ_pos _
theorem h₀_lower : t.rows ≤ (h₀ t)^2 := by
  rw [sq]
  exact (Study.radius_bound t).1
theorem h₀_upper : (h₀ t)^2 ≤ 4*t.rows := by
  rw [sq]
  exact (Study.radius_bound t).2.1
theorem stretch_pos : 1 ≤ stretch t := Nat.mul_pos (by decide) (logFactor_pos _)
theorem high_pos : 1 ≤ high t := Nat.mul_pos (by decide) (Nat.succ_pos _)
theorem high_le : high t ≤ wide t := Nat.mul_le_mul_left _ (by omega)
theorem high_rank : high t ≤ rank (size t) :=
  Nat.le_mul_of_pos_right _ (pow_pos (stretch_pos t) _)
theorem wide_total : wide t ≤ total (size t) :=
  Nat.le_mul_of_pos_right _ (pow_pos (stretch_pos t) _)

theorem scaled (v : 4194304 ≤ c) : Sized c (size t) := by
  refine ⟨(high_pos t).trans (high_rank t),Nat.mul_le_mul_right _ (high_le t),?_,?_⟩
  · change high t * _ ≤ (c+1) * (h₀ t*stretch t)^2
    rw [mul_pow,← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    have e := Nat.mul_le_mul_right ((h₀ t)^2) v
    have f := h₀_lower t
    have g := t.bounds
    unfold high
    rw [Nat.succ_mul c]
    omega
  · change (h₀ t*stretch t)^2 ≤ (c+1) * (high t * _)
    rw [mul_pow,← mul_assoc]
    refine Nat.mul_le_mul_right _ (le_trans (h₀_upper t) ?_)
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))
    unfold high
    omega

structure Body (F : Type) [Field F] [DecidableEq F] where
  t : Stage F
  x : Digit.Frame F
  K : Grid F
  j : ℕ
  base : Mem ℕ
  marked : Crest.Marked t x

namespace Body
variable (v : Body F)
def d : Market.Desk F := Classical.choose (assembled v.marked.opened v.marked.sums)

theorem stage : v.d.t = v.t := (Classical.choose_spec (assembled v.marked.opened v.marked.sums)).1
theorem frame : v.d.x = v.x := (Classical.choose_spec (assembled v.marked.opened v.marked.sums)).2

def code := (v.j,(size v.t,v.t.record v.x,v.K),v.base)
theorem code_eq : v.code = (v.j,data (size v.t) v.d v.K,v.base) := by
  unfold code data
  rw [v.stage,v.frame]

end Body

end NR15.Root.High
