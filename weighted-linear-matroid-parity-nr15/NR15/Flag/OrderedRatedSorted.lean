import NR15.Flag.OrderedRated

/-! In a ranked dictionary the physical priority and the induced
lexicographic label order coincide. -/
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
variable {j : I}

theorem high_le (u : rank i ≤ rank j) : high F v rank j ≤ high F v rank i :=
  span_mono (Set.image_mono fun _ g => u.trans_lt g)

theorem Catalog.exact (a : Catalog F real v label rank) (b : LinearIndependent F v)
    (g : real (label i) x) : x ∉ high F v rank i := by
  intro q
  apply linearIndependent_iff_notMem_span.mp b i
  apply span_mono _ (((a.leading i x g).eq le_rfl).mp q)
  exact Set.image_mono fun j p => ⟨Set.mem_univ _,fun e =>
    (show rank i < rank j from p).ne (congrArg rank e.symm)⟩

theorem Rated.sorted (u : Rated F real v label rank key)
    (a : Catalog F real v label rank) (b : LinearIndependent F v)
    (g : Function.Injective key) (e : rank i < rank j) :
    Higher key (label i) (label j) := by
  obtain ⟨x,t⟩ := a.actual i
  rcases Higher.trichotomy g (label i) (label j) with p|p|p
  · exact p
  · have h : real (label j) x := p ▸ t
    exact False.elim (a.exact b t (((a.leading j _ h).eq (high_le e.le)).mpr
      (subset_span ⟨_,e,rfl⟩)))
  exact False.elim (a.exact b t ((high_le e.le) (u _ _ _ t p)))

theorem Rated.iff_rank (u : Rated F real v label rank key)
    (a : Catalog F real v label rank) (b : LinearIndependent F v)
    (g : Function.Injective key) (h : Function.Injective rank) :
    rank i < rank j ↔ Higher key (label i) (label j) := by
  refine ⟨u.sorted a b g,?_⟩
  intro d
  by_contra! n
  rcases n.eq_or_lt with e|e
  · have l := h e
    subst j; exact d.asymm d
  exact d.asymm (u.sorted a b g e)

end NR15.Flag.Ordered
