import NR15.Flag.OrderedWeave

/-! Compress a finite order to independent natural-number keys. -/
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
variable [Fintype D]

theorem finite_rank {K : Type} [LinearOrder K] {f : D → K} (i : Function.Injective f) :
    ∃ g : D → ℕ, Function.Injective g ∧ ∀ a b, g a < g b ↔ f a < f b := by
  let s := fun a : D => univ.filter (fun b => f b < f a)
  let g := fun a => (s a).card
  have e (a b : D) (d : f a < f b) : g a < g b := by
    apply card_lt_card
    exact ⟨fun _ v => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp v).2.trans d)⟩,
      fun q => lt_irrefl _ ((mem_filter.mp (q (mem_filter.mpr ⟨mem_univ _,d⟩))).2)⟩
  refine ⟨g,?_,fun a b => ⟨?_,e a b⟩⟩
  · intro a b h
    rcases lt_trichotomy (f a) (f b) with d|d|d
    · exact False.elim ((e a b d).ne h)
    · exact i d
    exact False.elim ((e b a d).ne h.symm)
  intro h
  by_contra! n
  rcases n.eq_or_lt with p|p
  · exact h.ne (congrArg g (i p.symm))
  exact h.not_ge (e b a p).le

theorem weaving (dis : Set.PairwiseDisjoint Set.univ u)
    (f : ∀ j, Function.Injective (σ j)) (g : Function.Injective π) :
    ∃ κ, Weave u σ π κ := by
  obtain ⟨κ,w,e⟩ := finite_rank (Weave.injective dis f g)
  refine ⟨κ,w,?_,?_⟩
  · intro j a p b q
    rw [e,Weave.owned dis p,Weave.owned dis q]
    simp [Prod.Lex.toLex_lt_toLex]
  intro j k d a p b q
  rw [e,Weave.owned dis p,Weave.owned dis q]
  exact Prod.Lex.left _ _ (Nat.succ_lt_succ d)

end NR15.Flag.Ordered
