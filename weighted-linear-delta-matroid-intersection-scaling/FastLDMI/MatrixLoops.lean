import FastLDMI.Audit.MatrixLoops.Accounting
import FastLDMI.Audit.MatrixLoops.Panel
import FastLDMI.MM.Main
import LDMI.Interface

/-! # Integral matrix kernels with scalar counters and explicit conversion costs

The same fixed kernels work for all fields. The running time in each
clause is the observation of the displayed counter computation. Both
bounds concern that time. The lower bound accounts for integer table
conversion even inside recursive elimination and compacted pivots.
-/

namespace FastLDMI.Audit.MatrixLoops
open MM MM.Schur
open Coefficients (fee)

structure Checked (g : Kernels) (ε B C : ℝ) : Prop where
  positive : 0 < B ∧ 0 < C
  product : ∀ (F : Type) [Field F] {N m n k : ℕ}, 0 < N → m ≤ N → n ≤ N → k ≤ N →
    ∀ (X : Rect F m k) (Y : Rect F k n),
      let r := bank g.menu N X Y
      g.menu.task N (X,Y) r.value r.cost ∧ Matrix.of r.value = X*Y ∧
      lookup g.menu N k < r.cost ∧ (r.cost : ℝ) ≤ C * Bank.roof N k ε
  inverse : ∀ (F : Type) [Field F] {z : F → Bool} (test : LDMI.ZeroOracle z)
    {m n : ℕ} (X : Rect F m n),
      letI := test.equality
      let r := start z g.wide inverseEntry X
      inverseTask g.wide X r.value r.cost ∧ Profile X r.value ∧
      loads (depth m n) * fee g.wide.tables < r.cost ∧
      (r.cost : ℝ) ≤ B * ((max m n + 1 : ℕ) : ℝ)^(9/4+ε)
  compact : ∀ (F : Type) [Field F] {z : F → Bool} (test : LDMI.ZeroOracle z)
    {m : ℕ} (b : Flags m) (X : Sq F m),
      letI := test.equality
      let r := pivot z g.wide g.menu b X
      let k := (mask b).card
      compressedTask g.wide g.menu (X,b) r.value r.cost ∧ PivotResult X b r.value ∧
      (select b).cost + (loads (depth k k) + 2) * fee g.wide.tables +
        2 * lookup g.menu (m+1) k < r.cost ∧
      (r.cost : ℝ) ≤ factor B C ε * min (first (m+1) k ε) (second (m+1) k ε)

theorem checked {g : Kernels} {ε S T B C : ℝ} (u : Realizes g ε S T B C) :
    Checked g ε B C := by
  constructor
  · exact ⟨u.schur.pos,u.menu.pos⟩
  · intro F _ N m n k pos p q w X Y
    dsimp only
    rw [bank_exact]
    refine ⟨rfl,u.menu.good pos p q w X Y,bank_paid g.menu N X Y,?_⟩
    rw [Bank.run_cost]
    exact u.menu.bound F pos p q w
  · intro F _ z test m n X
    letI := test.equality
    dsimp only
    rw [generalized_exact (z := z) test]
    exact ⟨rfl,generalized_profile u.schur.good X,generalized_paid u.schur.good X,
      (Nat.cast_le.mpr (generalized_le u.schur.good X)).trans (u.schur.bound F m n)⟩
  · intro F _ z test m b X
    letI := test.equality
    dsimp only
    rw [compressed_exact (z := z) test,select_exact]
    refine ⟨rfl,compressed_valid u.schur.good u.menu.good b X,
      compressed_paid u.schur.good u.menu.good b X,?_⟩
    obtain ⟨_,v,t,h,_,le⟩ := u.pivot X b
    rw [show compressed g.wide g.menu b X = ⟨v,t⟩ from h]
    exact le

theorem kernels {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Kernels) (B C : ℝ), Checked g ε B C := by
  obtain ⟨g,_,_,B,C,p⟩ := matrix_kernels hε
  exact ⟨g,B,C,checked p⟩

end FastLDMI.Audit.MatrixLoops
