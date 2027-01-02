import NR15.Flag.PaleRank

/-! The label of a new white arm is appended to the one old
choice, if any. It never refers to a different new white arm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset Module
open scoped Classical
variable {F N H : Type} [Field F] [DecidableEq N] [Fintype N]
  {A : Wedge.Form F (N → F)} {d : Dual F (N → F)} {L : (N → F) →ₗ[F] (N → F)}
  {j : N} {h x y z u v : N → F} {s : N → ℤ}

variable [DecidableEq H] [Fintype H]
    {T : Set H} [Fintype ↥T] {U : ↥T → Type}
    [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    {seed : ∀ i,U i} {m : ↥T} {r : ∀ i,U i → ℕ}
    {stem : H → N} {w : ∀ i,U i → N → F}
    {π : ↥T → ℕ}

variable {D : Type} [DecidableEq D] {group : ∀ i,U i → Finset D}
   (none_label : ∀ i, group i (seed i) = ∅)
include none_label

theorem label_old (a : U m) :
    sum group (index seed m none a) = group m a := by
  ext l
  constructor
  · intro u
    obtain ⟨j,_,h⟩ := mem_biUnion.mp u
    by_cases t : j = m
    · subst j; rw [index,merge_main] at h; exact h
    rw [twin_zero _ _ t,none_label] at h
    exact (notMem_empty _ h).elim
  exact fun u => mem_biUnion.mpr ⟨m,mem_univ _,by rw [index,merge_main];exact u⟩

theorem label_new (q : Side seed m) (a : U m) :
    sum group (index seed m (some q) a) = group m a ∪ group (zoneOf q) (pick q) := by
  ext l
  constructor
  · intro u
    obtain ⟨j,_,h⟩ := mem_biUnion.mp u
    by_cases t : j = m
    · subst j; rw [index,merge_main] at h; exact mem_union_left _ h
    by_cases p : j = zoneOf q
    · subst j; rw [twin_at] at h; exact mem_union_right _ h
    rw [twin_away _ _ t p,none_label] at h
    exact (notMem_empty _ h).elim
  intro u
  rcases mem_union.mp u with h|h
  · exact mem_biUnion.mpr ⟨m,mem_univ _,by rw [index,merge_main];exact h⟩
  exact mem_biUnion.mpr ⟨zoneOf q,mem_univ _,by rw [twin_at];exact h⟩
end NR15.Flag.Ordered.Pale
