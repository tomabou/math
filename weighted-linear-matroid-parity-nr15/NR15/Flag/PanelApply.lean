import NR15.Flag.PanelCover

/-! Apply a rectangular sum directly to sparse physical names.
The inverse operation is identical apart from the sign and works
on the same stored source values. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Replay
open NR53 NR15.Run Roster Finset Lane
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}

open Numerical

abbrev Change (F : Type) := (Ids × Ids) × Bool × Grid F × Grid F

namespace Change

def aim (x : Change F) := x.1.1
def probe (x : Change F) := x.1.2
def old (x : Change F) := x.2.2.1
def cells (x : Change F) := x.2.2.2

def read (x : Change F) (j i : ℕ) :=
  let z := old x ((probe x).2 j) ((aim x).2 i)
  if x.2.1 then z - cells x i j else z + cells x i j
def line (x : Change F) (j : ℕ) :=
  scatter (aim x).1 (aim x).2 (read x j) (old x ((probe x).2 j))
def apply (x : Change F) :=
  scatter (probe x).1 (probe x).2 (line x) (old x)

variable {x : Change F}

theorem at_cell (u : i < (aim x).1) (v : j < (probe x).1)
    (a : Set.InjOn (aim x).2 (range (aim x).1))
    (b : Set.InjOn (probe x).2 (range (probe x).1)) :
    apply x ((probe x).2 j) ((aim x).2 i) = read x j i := by
  rw [apply,scatter_on v (fun k t e => congrArg (line x)
    (b (mem_range.mpr v) (mem_range.mpr t) e).symm)]
  exact scatter_on u fun k t e => congrArg (read x j)
    (a (mem_range.mpr u) (mem_range.mpr t) e).symm

theorem untouched (h : ∀ j < (probe x).1, i ≠ (probe x).2 j) :
    apply x i = old x i := scatter_off h

theorem outside (b : Set.InjOn (probe x).2 (range (probe x).1))
    (h : ∀ k < (aim x).1, i ≠ (aim x).2 k) :
    apply x j i = old x j i := by
  by_cases p : ∃ k < (probe x).1, (probe x).2 k = j
  · obtain ⟨k,v,rfl⟩ := p
    rw [apply,scatter_on v (fun l t e => congrArg (line x)
        (b (mem_range.mpr v) (mem_range.mpr t) e).symm)]
    exact scatter_off h
  rw [untouched (fun k t e => p ⟨k,t,e.symm⟩)]

end Change
end NR15.Flag.Replay
