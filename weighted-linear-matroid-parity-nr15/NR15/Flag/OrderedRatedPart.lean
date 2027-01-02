import NR15.Flag.OrderedWeaving

/-! A largest changed label belongs to a unique highest-priority
changed child. Higher-priority children have equal selections. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR15.Tier Finset Submodule Module
open scoped Classical
variable {F J M V I D : Type} [Field F] [DecidableEq D]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  {v : I → V} {i : I} {x y z : V} {P : Submodule F V}
  {real : Finset D → V → Prop} {label : I → Finset D} {rank : I → ℕ}
  {key : D → ℕ} {B A : Finset D}

variable {u : J → Set D} {σ : J → D → ℕ} {π : J → ℕ}
    {j k : J} {a b : D} {κ : D → ℕ}

def fragment (u : Set D) (B : Finset D) := B.filter (· ∈ u)

theorem moved {s : Set D} : a ∈ (fragment s A \ fragment s B) ↔
    a ∈ A \ B ∧ a ∈ s := by
  simp only [fragment,mem_sdiff,mem_filter]; tauto

theorem Weave.first (w : Weave u σ π κ) (p : ∀ a ∈ B, ∃ j, a ∈ u j)
    (v : Higher κ A B) :
    ∃ j, Higher (σ j) (fragment (u j) A) (fragment (u j) B) ∧
      ∀ k, π j < π k → fragment (u k) A = fragment (u k) B := by
  obtain ⟨t,m,r,s⟩ := v.maximal
  obtain ⟨j,h⟩ := p _ (mem_sdiff.mp m).1
  refine ⟨j,⟨t,moved.mpr ⟨m,h⟩,?_⟩,?_⟩
  · intro a n
    obtain ⟨u,g⟩ := moved.mp n
    exact (w.local_lt _ _ g _ h).mp (r _ u)
  intro k d
  ext a
  constructor
  · intro x
    by_contra y
    obtain ⟨m,g⟩ := moved.mp (mem_sdiff.mpr ⟨x,y⟩)
    exact (r a m).not_ge (w.between _ _ d _ h _ g).le
  intro x
  by_contra y
  obtain ⟨m,g⟩ := moved.mp (mem_sdiff.mpr ⟨x,y⟩)
  exact (w.between _ _ d _ h _ g).not_ge (s _ m)

end NR15.Flag.Ordered
