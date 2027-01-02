import NR15.Flag.LoomRead

/-! Sum all target levels by a uniform doubling scan. -/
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
variable {x : Board F} {y : Group F}

abbrev State (F : Type) := ℕ × Grid F

def add (x : Board F) (w : ℕ) (r : Grid F) :=
  rectangle (rows x) (cols x) (fun i j => r i j + slice x w i j)

def turn (x : Board F) (a : State F) : State F :=
  (2*a.1,add x a.1 a.2)

def walk (x : Board F) := scan (1,Formula.zeroGrid F) (fun _ => turn x)
def height (x : Board F) := logFactor (rows x) + 1
def run (x : Board F) := (walk x (height x)).2

theorem size (x : Board F) (l : ℕ) : (walk x l).1 = 2^l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change 2*(walk x l).1 = _
    rw [ih,pow_succ']

theorem seen (a : i < rows x) (b : j < cols x) (l : ℕ) :
    (walk x l).2 i j = ∑ k ∈ range l, ∑ t ∈ used (x,2^k,i/(2^k)), value x t i j := by
  induction l with
  | zero => rw [sum_range_zero]; rfl
  | succ l ih =>
    change add x (walk x l).1 (walk x l).2 i j = _
    rw [add,rectangle_in _ a b,ih,size,sum_range_succ,slice_eq (by positivity) b]

theorem complete (a : i < rows x) (b : j < cols x) :
    run x i j = ∑ t ∈ range (steps x), value x t i j := by
  rw [run,seen a b]
  simp only [used,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  obtain ⟨l,u,v,q⟩ := chosen a t
  rw [sum_eq_single_of_mem l (mem_range.mpr (show l < height x from Nat.lt_succ_of_le u)),
      ite_eq_left v]
  exact fun k _ n => ite_eq_right (fun e => n (q k e))

end NR15.Flag.Loom
