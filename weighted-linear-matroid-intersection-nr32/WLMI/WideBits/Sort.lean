import WLMI.WideBits.Certify

/-! # Sorting arbitrary blocks does not charge a nonlinear operand -/
noncomputable section
namespace WLMI.WideBits
open WLMI.Twin (tree Value Link base vec same inputLink inputValue asSum)
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.PivotBits WLMI.PivotBits.TraceCheck
open WLMI.Reduce.Sort
variable {m n h t q k p : ℕ}

theorem merge (d : Fin n) (A : Routine ℚ n m t) (B : Routine ℚ n k p)
    (ha : plain (tree A.code.program) = true) (hb : plain (tree B.code.program) = true) :
    plain (tree (Reduce.Sort.combine d A B).code.program) = true := by
  apply cat
  · apply fork
    · rfl
    · apply fork
      · apply cat; rfl; exact ha
      · apply cat; rfl; exact hb
  · rfl

theorem shift (A : Routine ℚ n k p) (e : Routine ℚ n m t = Routine ℚ n k p)
    (he : m = k) (ht : t = p) (ha : plain (tree A.code.program) = true) :
    plain (tree (e.mpr A).code.program) = true := by
  subst m t
  exact ha

theorem sorting (d : Fin n) (a : ℕ) (hp : 0 < m) (hm : m ≤ 2^a) :
    plain (tree (Reduce.Sort.order (K:=ℚ) d a hp hm).code.program) = true := by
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
      · apply WideBits.merge <;> apply ih

theorem layout (A : Routine ℚ n (h*m) t) (d : Fin n) (b : ℕ)
    (ha : plain (tree A.code.program) = true) :
    plain (tree (Reduce.layoutCode A d b).program) = true := by
  change (true && plain (tree A.code.program) && true) = true
  rw [ha]; rfl

end WLMI.WideBits
