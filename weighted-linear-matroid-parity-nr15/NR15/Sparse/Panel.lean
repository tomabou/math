import NR15.Sparse.Budget
import NR53.WideLabPullPrint
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shuttle

open NR53 Matrix Finset Module NR53.Wedge NR53.Skew Spin Spin.Deferred
open NR53.Branched Spin.Deferred.Ledger Wedge.Recover
open Spin.Deferred.Circuit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {m n r k j o i h : ℕ} {T U : I → ℝ} {a : I → X}
  {V : Type} [Fintype V] [DecidableEq V] {g : V} {B : Base V n} {D : V → Act F n}
  {e : Fin m ↪ Fin n} {H : Form F (Fin m → F)} {σ : Fin m → Bool}
  {l : List V} {d : Desk F} {b : Flip.Board F} {x : Flank F}

def Panel (d : Desk F) (n r j : ℕ) : Prop :=
  ∃ V : Type, ∃ _ : Fintype V, ∃ B : Base V n, ∃ D : V → Act F n, ∃ k σ H,
    Closing d (Function.Embedding.refl (Fin n)) B D k σ H ∧
    tally σ + 4*Fintype.card V + k + 1 ≤ r ∧ (∀ g, (D g).touched.ncard ≤ j)

theorem Panel.positive (u : Panel d n r j) : 1 ≤ r := by
  obtain ⟨V,_,B,D,k,σ,H,_,a,_⟩ := u
  omega

theorem Panel.width (u : Panel d n r j) : d.width = n := by
  obtain ⟨V,_,B,D,k,σ,H,z,_,_⟩ := u
  exact z.width

theorem listing (V : Type) [Fintype V] : ∃ l : List V, CutList l :=
  ⟨univ.toList,nodup_toList _,fun i => mem_toList.mpr (mem_univ i)⟩


end NR15.Shuttle
