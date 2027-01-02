import NR53.DelayGoal
import NR53.Loops

/-! Install an explicit output pass after the complete search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flow
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ}

/-- One output bit per original pair. A zero-row input uses the all-false default. -/
def outputCells (x : Input F) : ℕ := if 0 < x.rows then x.pairs else 0

/-- Read the bit at the current index and write it to the same index of a fresh mask. -/
def outputStep (F : Type) : Code F ((Mem Bool × ℕ) × Mem Bool) (Mem Bool) :=
  .seq (.pair (.pair .snd (.seq .fst .snd)) (.seq .fst .get)) .put

def outputCount (F : Type) : Code F (Input F × Mem Bool) ℕ :=
  .seq (.pair
    (.branch (.seq (.pair (.num 0) (.seq (.seq .fst .fst) .fst)) .lt)
      (.num 1) (.num 0))
    (.seq (.seq .fst .fst) .snd)) .times

def outputCode (F : Type) : Code F (Input F × Mem Bool) (Mem Bool) :=
  .seq (.pair (.pair .snd (outputCount F)) (.seq (.bit false) .empty)) (.loop (outputStep F))

def materialize (p : Flow F (Input F) (Mem Bool)) : Flow F (Input F) (Mem Bool) :=
  .seq (.pair (.core .id) p) (.core (outputCode F))

/-! Count the exact read and write at every output index. -/
theorem count_meter (q : ℕ) (x : Input F) (s : Mem Bool) :
    (outputCount F).metered q (x,s) = (outputCells x,5) := by
  by_cases h : 0 < x.1.1 <;>
    simp [outputCount,Code.metered,outputCells,Input.rows,Input.pairs,h]

theorem output_loop (F : Type) [Field F] [DecidableEq F] (q : ℕ) (s : Mem Bool) (n : ℕ) :
    iterations ((outputStep F).metered q) s (fun _ => false) n =
      (tab false n s,1+n*(q+3)) := by
  induction n with
  | zero =>
    apply Prod.ext
    · funext i
      simp [iterations,tab]
    simp [iterations]
  | succ n ih =>
    rw [iterations,ih]
    simp only [outputStep,Code.metered,zero_add]
    rw [tab_succ,Nat.succ_mul]
    congr 1
    omega

end NR53.Flow
