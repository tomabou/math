import FastLDMI.Audit.LiveTables.Product

/-! Preserve both sides of the original time inequalities with the same constants. -/

namespace FastLDMI.Audit.LiveTables
open MM MM.Schur Coefficients
open MatrixLoops (loads lookup select)
noncomputable section

variable {s : Seed} {g : Kernels} {ε x y z t C S T B : ℝ}

structure Core (g : Kernels) (ε B C : ℝ) : Prop where
  positive : 0 < B ∧ 0 < C
  product : ∀ (F : Type) [Field F] {N m n k : ℕ}, 0 < N → m ≤ N → n ≤ N → k ≤ N →
    ∀ (X : Rect F m k) (Y : Rect F k n),
      let r := LiveMM.bank g.menu N X Y
      g.menu.task N (X,Y) r.value r.cost ∧ Matrix.of r.value = X*Y ∧
      lookup g.menu N k < r.cost ∧ (r.cost : ℝ) ≤ C * Bank.roof N k ε
  inverse : ∀ (F : Type) [Field F] {z : F → Bool} (test : LDMI.ZeroOracle z)
    {m n : ℕ} (X : Rect F m n),
      letI := test.equality
      let r := LiveMM.generalized z g.wide X
      inverseTask g.wide X r.value r.cost ∧ Profile X r.value ∧
      loads (depth m n) * fee g.wide.tables < r.cost ∧
      (r.cost : ℝ) ≤ B * ((max m n + 1 : ℕ) : ℝ)^(9/4+ε)
  compact : ∀ (F : Type) [Field F] {z : F → Bool} (test : LDMI.ZeroOracle z)
    {m : ℕ} (b : Flags m) (X : Sq F m),
      letI := test.equality
      let r := LiveMM.compressed z g.wide g.menu b X
      let k := (mask b).card
      compressedTask g.wide g.menu (X,b) r.value r.cost ∧ PivotResult X b r.value ∧
      (select b).cost + (loads (depth k k) + 2) * fee g.wide.tables +
        2 * lookup g.menu (m+1) k < r.cost ∧
      (r.cost : ℝ) ≤ factor B C ε * min (first (m+1) k ε) (second (m+1) k ε)

theorem core (h : MatrixLoops.Checked g ε B C) : Core g ε B C := by
  refine ⟨h.positive,?_,?_,?_⟩
  · intro F _ N m n k p u v w X Y
    simpa only [LiveMM.bank_exact,MatrixLoops.bank_exact] using h.product F p u v w X Y
  · intro F _ z test m n X
    letI := test.equality
    simpa only [LiveMM.generalized_exact (z := z) test,
      MatrixLoops.generalized_exact (z := z) test] using h.inverse F test X
  · intro F _ z test m b X
    letI := test.equality
    simpa only [LiveMM.compressed_exact (z := z) test,
      MatrixLoops.compressed_exact (z := z) test] using h.compact F test b X

theorem Core.recursive_bound (h : Core g ε B C) (a : Good g.wide)
    (F : Type) [Field F] {z : F → Bool} (test : LDMI.ZeroOracle z) (m n : ℕ) :
    ((recCost g.wide F (depth m n) + 27 * depth m n : ℕ) : ℝ) ≤
      B * ((max m n + 1 : ℕ) : ℝ)^(9/4+ε) := by
  letI := test.equality
  have b := (h.inverse F test (0 : Rect F m n)).2.2.2
  rw [LiveMM.generalized_exact (z := z) test,generalized_cost a] at b
  refine (Nat.cast_le.mpr ?_).trans b
  unfold solveTime
  omega

end
end FastLDMI.Audit.LiveTables
