import FastLDMI.Audit.LiveMM.Compact
import FastLDMI.Audit.LiveMM.Principal
import FastLDMI.Audit.MatrixLoops.Accounting
import FastLDMI.MM.Main
import LDMI.Interface

/-! Upper and lower bounds on the elapsed times of the joint interpreters. -/

namespace FastLDMI.Audit.LiveMM
open MM MM.Schur
open Coefficients (fee)
open MatrixLoops (loads lookup select select_exact)
open MatrixLoops (bank_paid generalized_paid eliminate_paid principal_paid compressed_paid)

def Accurate (s : Seed) (x y z t C : ℝ) : Prop :=
  0 < C ∧ ∀ {F : Type} [Field F] {N m n k : ℕ},
    1 ≤ N → m ≤ ⌈(N : ℝ)^x⌉₊ → n ≤ ⌈(N : ℝ)^y⌉₊ → k ≤ ⌈(N : ℝ)^z⌉₊ →
    ∀ (X : Mat F m k) (Y : Mat F k n),
      let r := multiply s N X Y
      s.productTask N (X,Y) r.value r.cost ∧ r.value = product X Y ∧
      fee s.tables < r.cost ∧ (r.cost : ℝ) ≤ C * (N : ℝ)^t

theorem accurate {s : Seed} {x y z t C : ℝ} (u : Certified s x y z t C) :
    Accurate s x y z t C := by
  refine ⟨u.pos,?_⟩
  intro F _ N m n k h p q w X Y
  obtain ⟨a,b⟩ := u.valid h p q w X Y
  dsimp only
  rw [multiply_exact]
  exact ⟨rfl,a,MatrixLoops.seed_paid _ _ _ _,b⟩

structure Checked (g : Kernels) (ε S T B C : ℝ) : Prop where
  positive : 0 < B ∧ 0 < C
  wide : Accurate g.wide 1 1 1 (9/4+ε) S
  thin : Accurate g.thin 1 1 (1/2) (2+ε) T
  product : ∀ (F : Type) [Field F] {N m n k : ℕ}, 0 < N → m ≤ N → n ≤ N → k ≤ N →
    ∀ (X : Rect F m k) (Y : Rect F k n),
      let r := bank g.menu N X Y
      g.menu.task N (X,Y) r.value r.cost ∧ Matrix.of r.value = X*Y ∧
      lookup g.menu N k < r.cost ∧ (r.cost : ℝ) ≤ C * Bank.roof N k ε
  inverse : ∀ (F : Type) [Field F] {z : F → Bool} (test : LDMI.ZeroOracle z)
    {m n : ℕ} (X : Rect F m n),
      letI := test.equality
      let r := generalized z g.wide X
      inverseTask g.wide X r.value r.cost ∧ Profile X r.value ∧
      loads (depth m n) * fee g.wide.tables < r.cost ∧
      (r.cost : ℝ) ≤ B * ((max m n + 1 : ℕ) : ℝ)^(9/4+ε)
  report : ∀ (F : Type) [Field F] {z : F → Bool} (test : LDMI.ZeroOracle z)
    {m n : ℕ} (X : Rect F m n),
      letI := test.equality
      let r := eliminate z g.wide X
      eliminateTask g.wide X r.value r.cost ∧ ValidReport X r.value ∧
      (loads (depth m n) + 2) * fee g.wide.tables < r.cost ∧
      (r.cost : ℝ) ≤ B * ((max m n + 1 : ℕ) : ℝ)^(9/4+ε)
  principal : ∀ (F : Type) [Field F] {z : F → Bool} (test : LDMI.ZeroOracle z)
    {m : ℕ} (b : Flags m) (X : Sq F m),
      letI := test.equality
      let r := LiveMM.principal z g.wide b X
      pivotTask g.wide (X,b) r.value r.cost ∧ PivotResult X b r.value ∧
      (loads (depth m m) + 2) * fee g.wide.tables < r.cost ∧
      (r.cost : ℝ) ≤ B * ((max m m + 1 : ℕ) : ℝ)^(9/4+ε)
  compact : ∀ (F : Type) [Field F] {z : F → Bool} (test : LDMI.ZeroOracle z)
    {m : ℕ} (b : Flags m) (X : Sq F m),
      letI := test.equality
      let r := compressed z g.wide g.menu b X
      let k := (mask b).card
      compressedTask g.wide g.menu (X,b) r.value r.cost ∧ PivotResult X b r.value ∧
      (select b).cost + (loads (depth k k) + 2) * fee g.wide.tables +
        2 * lookup g.menu (m+1) k < r.cost ∧
      (r.cost : ℝ) ≤ factor B C ε * min (first (m+1) k ε) (second (m+1) k ε)

theorem checked {g : Kernels} {ε S T B C : ℝ} (u : Realizes g ε S T B C) :
    Checked g ε S T B C := by
  constructor
  · exact ⟨u.schur.pos,u.menu.pos⟩
  · exact accurate u.wide
  · exact accurate u.thin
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
  · intro F _ z test m n X
    letI := test.equality
    dsimp only
    rw [eliminate_exact (z := z) test]
    exact ⟨rfl,eliminate_valid u.schur.good X,eliminate_paid u.schur.good X,
      (Nat.cast_le.mpr (eliminate_le u.schur.good X)).trans (u.schur.bound F m n)⟩
  · intro F _ z test m b X
    letI := test.equality
    dsimp only
    rw [principal_exact (z := z) test]
    exact ⟨rfl,principal_valid u.schur.good b X,principal_paid u.schur.good b X,
      (Nat.cast_le.mpr (principal_le u.schur.good b X)).trans (u.schur.bound F m m)⟩
  · intro F _ z test m b X
    letI := test.equality
    dsimp only
    rw [compressed_exact (z := z) test,select_exact]
    refine ⟨rfl,compressed_valid u.schur.good u.menu.good b X,
      compressed_paid u.schur.good u.menu.good b X,?_⟩
    obtain ⟨_,v,t,h,_,le⟩ := u.pivot X b
    rw [show Schur.compressed g.wide g.menu b X = ⟨v,t⟩ from h]
    exact le

end FastLDMI.Audit.LiveMM
