import FastLDMI.LiveMM
import FastLDMI.Execution.Tables.Core

/-! The selected rectangular tables and their original limits on dimensions and work. -/

namespace FastLDMI.Audit.LiveTables
open MM MM.Schur Coefficients
open MatrixLoops (loads lookup select)
noncomputable section

variable {s : Seed} {g : Kernels} {ε x y z t C S T B : ℝ}

def Rectangular (s : MM.Seed) (x y z t C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] {N m n k : ℕ}, 1 ≤ N → m ≤ ⌈(N:ℝ)^x⌉₊ →
    n ≤ ⌈(N:ℝ)^y⌉₊ → k ≤ ⌈(N:ℝ)^z⌉₊ → ∀ (X : Rect F m k) (Y : Rect F k n),
      let v := LiveMM.multiply s N X Y
      v = s.run N X Y ∧ Matrix.of v.value = X * Y ∧
      fee s.tables < v.cost ∧ (v.cost:ℝ) ≤ C * (N:ℝ)^t

theorem rectangular (h : CheckedTables.Rectangular s x y z t C) : Rectangular s x y z t C := by
  intro F _ N m n k p u v w X Y
  simpa only [LiveMM.multiply_exact,MatrixLoops.multiply_exact] using h F p u v w X Y

theorem Rectangular.accurate (h : Rectangular s x y z t C) (c : 0 < C) :
    LiveMM.Accurate s x y z t C := by
  refine ⟨c,?_⟩
  intro F _ N m n k p u v w X Y
  obtain ⟨e,a,b,d⟩ := h F p u v w (Matrix.of X) (Matrix.of Y)
  refine ⟨e.symm,?_,b,d⟩
  funext i j
  exact (congrArg (fun M : Rect F m n => M i j) a).trans Matrix.mul_apply

theorem Rectangular.good (h : Rectangular s 1 1 1 t C) : Good s := by
  intro F _ L m n k p u v w X Y
  have a : L ≤ ⌈(L : ℝ)^(1 : ℝ)⌉₊ := by simp
  obtain ⟨e,b,_⟩ := h F p (u.trans a) (v.trans a) (w.trans a) X Y
  rw [← e]
  exact b

theorem Rectangular.work_bound (h : Rectangular s 1 1 1 t C) (F : Type) [Field F]
    {L m n k : ℕ} (hl : 0 < L) (hm : m ≤ L) (hn : n ≤ L) (hk : k ≤ L) :
    (s.work F L m n k : ℝ) ≤ C * (L : ℝ)^t := by
  have a : L ≤ ⌈(L : ℝ)^(1 : ℝ)⌉₊ := by simp
  obtain ⟨e,_,_,b⟩ := h F hl (hm.trans a) (hn.trans a) (hk.trans a)
    (0 : Rect F m k) (0 : Rect F k n)
  rw [e,Seed.run_eq] at b
  exact b

end
end FastLDMI.Audit.LiveTables
