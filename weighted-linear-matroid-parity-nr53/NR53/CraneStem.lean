import NR53.CraneBound

/-! Every stored part containing a row gives a suffix test on the same immutable directory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Borders
open Finset Front Reserve.Bundle
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k n m r s t b : ℕ} {x : I → X} {d e : Ids} {q : Mem Bool}
  {f g : ℕ → Bool} {a : (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {B : I → Index} {D : I → Ids} {S : I → Shelf}
  {v : Mem ℕ} {A : I → (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {P Q : I → ℕ → Bool} {K : I → ℕ}

open Phys Phys.BranchOrder
variable {x₀ : Cabinet F} {D₀ d₀ : ℕ} {L : Set (Fin n)} {r₀ : Fin n}

theorem branch_suffix (q : Short (BranchOrder.chart n x₀) D₀) (o : Bands.Ordered n x₀)
    (e : x₀.1.1.1.1.1.2 ≤ n) (h : Stem x₀ L d₀ r₀)
    (z : ∃ r ∈ L, r.val < x₀.1.1.1.1.1.2) (v : ∀ i : Fin n, f i.val = true ↔ i ∈ L) :
    Suffix (directory (BranchOrder.chart n x₀) D₀) f := by
  intro i j b t l w
  have g := (aligned q b t).2 l
  let a : Fin n := ⟨_,(BranchOrder.inverse q (b.trans_lt t)).1⟩
  let c : Fin n := ⟨_,(BranchOrder.inverse q t).1⟩
  have y : BranchOrder.bucket (BranchOrder.chart n x₀) a.val = BranchOrder.bucket (BranchOrder.chart n x₀) c.val := by
    rw [← major_eq (a:=BranchOrder.chart n x₀) a.isLt,← major_eq (a:=BranchOrder.chart n x₀) c.isLt]
    exact l
  have r : (seat x₀ a).1 = (seat x₀ c).1 := by
    unfold BranchOrder.bucket at y
    split_ifs at y
    · rw [Fin.ext y]
    · omega
    · omega
    exact Nat.add_left_cancel y
  exact (v c).mpr (follows o h e z ((v a).mp w) r g)

end NR53.Reserve.Borders
