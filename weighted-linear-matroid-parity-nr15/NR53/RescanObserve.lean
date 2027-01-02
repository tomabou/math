import NR53.RescanState
import NR53.RivalStage

/-! The observation copies the returned membership bit at precisely the indices fixed on entry. The low band leaves the old mask unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}

def paint (a : Settings) (s : State F) :=
  tab false a.1.2 (fun i => if a.2.2.2 i then s.1.1 i else a.2.2.1 i)

def observeNow (a : Settings) (s : State F) :=
  decide (a.2.1.1^5 ≤ a.2.1.2) && decide (radius a ≤ errorCount a s)

def fresh (a : Settings) (s : State F) :=
  if observeNow a s then paint a s else a.2.2.1

omit [Field F] [DecidableEq F] in
theorem paint_correct : chosen a.1.2 (paint a s) = align (selected a s) (marked a) (visible a) := by
  ext i
  by_cases g : a.2.2.2 i.val <;>
    simp [paint,align,selected,visible,marked,tab_in,i.isLt,g]

omit [Field F] [DecidableEq F] in
theorem fresh_correct :
    chosen a.1.2 (fresh a s) = if a.2.1.1^5 ≤ a.2.1.2 then
      repair (selected a s) (marked a) (visible a) (radius a) else marked a := by
  by_cases h : a.2.1.1^5 ≤ a.2.1.2
  · by_cases z : radius a ≤ errorCount a s
    · simp only [fresh,observeNow,h,z,decide_true,Bool.and_self,ite_true,paint_correct,
        repair,← show errorCount a s = mismatch (selected a s) (marked a) (visible a) from rfl]
    · simp only [fresh,observeNow,h,decide_true,z,decide_false,Bool.and_false,
        Bool.false_eq_true,ite_false,ite_true,repair,
        ← show errorCount a s = mismatch (selected a s) (marked a) (visible a) from rfl]
      rfl
  · simp [fresh,observeNow,h,marked]

end NR53.Branched.Rescan
