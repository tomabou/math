import Rank2.UniformElim.Definition

/-! Linear scans built from charged tests. The false branch is a literal,
    so the emitted expression and its execution are both linear. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission Run

variable {n a : ℕ} {W : Shape}

def scan (f : Fin n → Emit W .num) : (a : ℕ) → a ≤ n → Emit W .flag
  | 0, _ => (flag false).charge 1
  | a+1, ha => (Emission.cond (isZero (f ⟨a,ha⟩))
      (scan f a (Nat.le_of_succ_le ha)) (flag true)).charge 3

theorem scan_work {f : Fin n → Emit W .num} (hf : ∀ i, (f i).work ≤ 5) (ha : a ≤ n) :
    (scan f a ha).work ≤ 11*a+2 := by
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    have hw := ih (Nat.le_of_succ_le ha)
    have h₀ := hf ⟨a,ha⟩
    simp only [scan, charge, Emission.cond, isZero, flag]
    omega

variable {K : Type} [Field K] [DecidableEq K]

theorem scan_ok {f : Fin n → Emit W .num} {g : K → ℕ} {x : W.w K} {y : Fin n → K}
    (hf : ∀ i, Meets ((f i).code.run g x) (y i) 4 0) (ha : a ≤ n) :
    Meets ((scan f a ha).code.run g x)
      (decide (∃ i : Fin n, i.val < a ∧ y i ≠ 0)) (6*a+1) 0 := by
  induction a with
  | zero =>
    have he : ¬ ∃ i : Fin n, i.val < 0 ∧ y i ≠ 0 := by simp
    rw [decide_eq_false he]
    exact ⟨rfl,le_rfl,le_rfl⟩
  | succ a ih =>
    have hu := ih (Nat.le_of_succ_le ha)
    let i : Fin n := ⟨a,ha⟩
    have ht : Meets ((isZero (f i)).code.run g x) (decide (y i = 0)) 5 0 := by
      obtain ⟨hv,hw,hh⟩ := hf i
      simp only [code_isZero, Code.run, Run.bind, Run.step, Meets, hv, Nat.max_zero]
      exact ⟨trivial,by omega,hh⟩
    rw [scan, code_charge, code_cond]
    apply Meets.weaken (w := 5+(1+(6*a+1))) (h := max 0 0) _ (by omega) le_rfl
    apply Code.cond_meets ht
    by_cases h : y i = 0
    · have he : (∃ j : Fin n, j.val < a+1 ∧ y j ≠ 0) ↔
          ∃ j : Fin n, j.val < a ∧ y j ≠ 0 := by
        constructor
        · rintro ⟨j,hj,hy⟩
          have hh : j.val ≠ a := fun e => hy ((congrArg y (show j = i from Fin.ext e)).trans h)
          exact ⟨j,by omega,hy⟩
        · rintro ⟨j,hj,hy⟩
          exact ⟨j,by omega,hy⟩
      rw [decide_eq_true h, ite_eq_left rfl, decide_eq_decide.mpr he]
      exact hu
    · have he : ∃ j : Fin n, j.val < a+1 ∧ y j ≠ 0 := ⟨i,Nat.lt_succ_self _,h⟩
      rw [decide_eq_false h, ite_eq_right (by decide), decide_eq_true he]
      exact ⟨rfl,by change 1 ≤ 6*a+1; omega,le_rfl⟩

theorem detect_ok {f : Fin n → Emit W .num} {g : K → ℕ} {x : W.w K} {y : Fin n → K}
    (hf : ∀ i, Meets ((f i).code.run g x) (y i) 4 0) :
    Meets ((scan f n le_rfl).code.run g x)
      (decide (∃ i, y i ≠ 0)) (6*n+1) 0 := by
  simpa only [Fin.isLt, true_and] using scan_ok hf le_rfl

end Rank2.UniformElim
