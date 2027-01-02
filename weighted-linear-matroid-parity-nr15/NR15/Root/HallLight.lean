import NR15.Root.HallWin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] {P V R H E D Q W : Finset ℕ} {A B C : Columns F}
    {a b c d x y : Col F} {i j k : ℕ} {m : ℕ → ℕ}

/-- Removing transit positions unseen from the retained rows. -/
structure Light (R V : Finset ℕ) (A : Columns F) (H : Finset ℕ) : Prop where
  sub : H ⊆ R
  base : R \ V ⊆ H
  quiet : ∀ j ∈ V, j ∉ H → Vanish H (A j)
  lit : Alive H (V ∩ H) A

theorem select_inter (s : P ⊆ H) : P ∩ (V ∩ H) = P ∩ V := by
  ext i
  rw [mem_inter,mem_inter,mem_inter]
  exact ⟨fun u => ⟨u.1,u.2.1⟩,fun u => ⟨u.1,u.2,s u.1⟩⟩

theorem select_sdiff (s : P ⊆ H) : P \ (V ∩ H) = P \ V := by
  ext i
  rw [mem_sdiff,mem_sdiff,mem_inter]
  exact ⟨fun u => ⟨u.1,fun z => u.2 ⟨z,s u.1⟩⟩,fun u => ⟨u.1,fun z => u.2 z.1⟩⟩

theorem select_pair (s : P ⊆ H) :
    Pair (V ∩ H) A a b P ↔ Pair V A a b P := by
  constructor
  · intro t
    refine ⟨by rw [← select_sdiff s]; exact t.two,fun x z => t.inject x ?_⟩
    rw [select_inter s]; exact z
  intro t
  refine ⟨by rw [select_sdiff s,t.two],fun x z => t.inject x ?_⟩
  rw [select_inter s] at z; exact z

theorem select_project (s : P ⊆ H) :
    Project (V ∩ H) A a b P i x ↔ Project V A a b P i x := by
  constructor
  · intro t
    have y := t.transit
    rw [select_inter s] at y
    exact ⟨y,t.first,t.second⟩
  intro t
  exact ⟨fun _ m => t.transit _ ((select_inter s).subset m),t.first,t.second⟩

end NR15.Root.Hall
