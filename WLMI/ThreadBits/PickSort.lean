import WLMI.ThreadBits.FinishWide

/-! # Sorting arbitrary blocks does not charge a nonlinear operand -/
noncomputable section
namespace WLMI.ThreadBits.Picker
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
open WLMI.Reduce.Sort
variable {K : Type} [Field K] [DecidableEq K] {m n h t q k p : ℕ}

theorem merge (d : Fin n) (A : Routine K n m t) (B : Routine K n k p)
    (ha : plain (tree A.code.program) = true) (hb : plain (tree B.code.program) = true) :
    plain (tree (Reduce.Sort.combine d A B).code.program) = true := by
  apply cat
  · apply fork
    · rfl
    · apply fork
      · apply cat; rfl; exact ha
      · apply cat; rfl; exact hb
  · rfl

theorem shift (A : Routine K n k p) (e : Routine K n m t = Routine K n k p)
    (he : m = k) (ht : t = p) (ha : plain (tree A.code.program) = true) :
    plain (tree (e.mpr A).code.program) = true := by
  subst m t
  exact ha

theorem sorting (d : Fin n) (a : ℕ) (hp : 0 < m) (hm : m ≤ 2^a) :
    plain (tree (Reduce.Sort.order (K:=K) d a hp hm).code.program) = true := by
  induction a generalizing m with
  | zero =>
    have eq : m = 1 := by simp only [pow_zero] at hm; omega
    subst m
    rfl
  | succ a ih =>
    by_cases he : m = 1
    · subst m
      rfl
    · rw [Reduce.Sort.order]
      simp only [Nat.recAux]
      rw [dite_eq_right he]
      apply shift
      · omega
      · congr 1; omega
      · apply Picker.merge <;> apply ih

end WLMI.ThreadBits.Picker

namespace WLMI.ThreadBits.Picker
open WLMI.Model WLMI.Model.Build
variable {K : Type} [Field K] [DecidableEq K] {r n b : ℕ}
def init (i : Fin n) : Build K (fun (_ : Normalize.In K r n) (_ : Fin r) => i) (1+r*5) :=
  table (atom (.index i))

end WLMI.ThreadBits.Picker
end
mirror_code WLMI.ThreadBits.Picker.init
