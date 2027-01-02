import NR15.Flag.LoomBook

/-! Charge each selected block to a source change in its parent.
The right endpoint of the target list counts as a change. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open Dyad
variable {x : Board F} {y : Group F}

def edges (x : Board F) (t : ℕ) : Finset ℕ :=
  (range (rows x)).filter fun i => i+1 = rows x ∨ (op x t i).1 ≠ (op x t (i+1)).1

theorem along (u : i ≤ j) (h : j < rows x)
    (e : ∀ k, i ≤ k → k < j → k ∉ edges x t) :
    (op x t i).1 = (op x t j).1 := by
  induction j, u using Nat.le_induction with
  | base => rfl
  | succ j u ih =>
    rw [ih (by omega) (fun k p l => e k p (by omega))]
    exact by_contradiction fun n => e j u (by omega)
      (mem_filter.mpr ⟨mem_range.mpr (by omega),.inr n⟩)

theorem split (u : Inside w k i) (h : i < rows x)
    (q : ¬ Whole (equal x t (op x t i).1) w k) :
    ∃ j ∈ edges x t, Inside w k j := by
  by_contra! b
  apply q
  intro j p
  have f : j < rows x := by
    by_contra! n
    have m : rows x - 1 ∈ edges x t :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),.inl (by omega)⟩
    exact b _ m ⟨by have := u.1; omega,by have := p.2; omega⟩
  refine ⟨f,?_⟩
  rcases le_total j i with l|l
  · exact along l h (fun _ v e m => b _ m ⟨p.1.trans v,e.trans u.2⟩)
  exact (along l f (fun _ v e m => b _ m ⟨u.1.trans v,e.trans p.2⟩)).symm

theorem changes (u : 0 < w) (v : fits (x,w,k) t) :
    ∃ j ∈ edges x t, Inside (2*w) (k/2) j :=
  split (parent (begins u)) (v.1 _ (begins u)).1 v.2

end NR15.Flag.Loom
