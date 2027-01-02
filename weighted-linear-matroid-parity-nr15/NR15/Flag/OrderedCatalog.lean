import NR15.Flag.OrderedLift

/-! Ordered realized channels, including the empty selection. This
is an interface to the actual product dictionary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR15.Tier Finset Submodule Module
open scoped Classical
variable {F J M V K I D : Type} [Field F] [LinearOrder K]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  {v : I → V} {key : I → K} {i : I} {x y z : V}
  {P W : Submodule F V}
variable [DecidableEq D]
  {real : Finset D → V → Prop} {label : I → Finset D} {rank : I → ℕ}
  {blank : I} {B : Finset D}

def high (F : Type) [Field F] [Module F V] (v : I → V) (rank : I → ℕ) (i : I) :=
  span F (v '' {j | rank i < rank j})

structure Catalog (F : Type) [Field F] [Module F V]
    (real : Finset D → V → Prop) (v : I → V)
    (label : I → Finset D) (rank : I → ℕ) : Prop where
  actual : ∀ i, ∃ x, real (label i) x
  leading : ∀ i x, real (label i) x → Leads (high F v rank i) x (v i)
  strict : ∀ i B x, real B x → label i ⊂ B → x ∈ high F v rank i
  full : ∀ B x, real B x → x ∈ span F (Set.range v)

namespace Catalog
variable (a : Catalog F real v label rank)
include a

theorem generated [Finite I] (S : Set I)
    (up : ∀ i ∈ S, ∀ j, rank i < rank j → j ∈ S)
    (g : ∀ i ∈ S, ∀ x, real (label i) x → x ∈ P)
    (m : i ∈ S) : v i ∈ P := by
  let _ := Fintype.ofFinite I
  by_contra n
  let s := univ.filter (fun i => i ∈ S ∧ v i ∉ P)
  obtain ⟨j,h,r⟩ := exists_max_image s rank ⟨i,mem_filter.mpr ⟨mem_univ _,m,n⟩⟩
  obtain ⟨b,k⟩ := (mem_filter.mp h).2
  obtain ⟨x,e⟩ := a.actual j
  apply k
  apply ((a.leading _ _ e).eq ?_).mp (g _ b _ e)

  apply span_le.mpr
  rintro _ ⟨l,u,rfl⟩
  by_contra t
  exact not_lt_of_ge (r l (mem_filter.mpr ⟨mem_univ _,up j b l u,t⟩)) u

theorem fit (q : real B x) (w : label i ⊆ B) :
    x ∈ span F (v '' {j | j = i ∨ rank i < rank j}) := by
  let U := span F (v '' {j | j = i ∨ rank i < rank j})
  have h : high F v rank i ≤ U := span_mono
    (Set.image_mono (fun _ g => Or.inr g))
  rcases eq_or_ssubset_of_subset w with e|n
  · rw [← e] at q
    exact ((a.leading _ _ q).eq h).mpr (subset_span ⟨_,Or.inl rfl,rfl⟩)
  exact h (a.strict _ _ _ q n)

theorem inverse [Finite I] (first : ∀ i, i ≠ blank → rank blank < rank i)
    (ne : ∀ j, label j = ∅ → j = blank)
    (h : i ≠ blank) :
    v i ∈ span F {x | ∃ B, B ≠ ∅ ∧ real B x} := by
  refine a.generated {j | rank blank < rank j} ?_ ?_ (first i h)
  · intro _ b _ w
    exact lt_trans b w
  intro j b x e
  exact subset_span ⟨label j,fun u => (show rank blank < rank j from b).ne (congrArg rank (ne j u).symm),e⟩

end Catalog
end NR15.Flag.Ordered
