import NR15.Flag.OrderedBattle

/-! Transfer lexicographic dominance to a parent, using a local
trace only for combinations that improve the ordered tuple. -/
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
open NR15.Root.Slots
variable [Fintype J] [DecidableEq J] {Y : J → Type} {u : ∀ j, Y j → M}
  {r : ∀ j, Y j → ℕ} {a : ∀ j, Y j} {f : (J → M) → V}
  {old : J → Finset D → M → Prop} {π : J → ℕ}
  {unite : (∀ j,Y j) → Finset D} {group : ∀ j,Y j → Finset D}
  {σ : J → D → ℕ} {own : J → Set D} {t : J → M}
  {src : I → ∀ j,Y j}

variable (m : Merge old group (fun i => fragment (own i)) real unite f)
    (sep : Multi F f)
    (cover : ∀ B x, real B x → ∀ d ∈ B, ∃ j, d ∈ own j)
    (child : ∀ j, Catalog F (old j) (u j) (group j) (r j))
    (prior : ∀ i b, Wins π r (src i) b → f (evaluate u b) ∈ high F v rank i)

include m sep cover child prior
theorem Merge.rated (weave : Weave own σ π key)
    (valid : ∀ j, Rated F (old j) (u j) (group j) (r j) (σ j)) :
    Rated F real v (unite ∘ src) rank key := by
  intro i B x e g
  obtain ⟨j,l,d⟩ := weave.first (cover _ _ e) g
  obtain ⟨t,h,rfl⟩ := m.back _ _ e
  change Higher (σ j) (fragment (own j) (unite (src i))) _ at l
  rw [m.split] at l
  apply sep.better j (valid j _ _ _ (h j) l) _ _ (prior i)
  · intro k q
    have z : fragment (own k) (unite (src i)) = _ := d k q
    rw [m.split] at z
    exact (child k).fit (h k) z.le
  exact fun k => (child k).full _ _ (h k)

theorem Merge.ranked [Fintype D] (dis : Set.PairwiseDisjoint Set.univ own)
    (inj : Function.Injective π)
    (valid : ∀ j, Ranked F (old j) (u j) (group j) (r j)) :
    Ranked F real v (unite ∘ src) rank := by
  choose σ u w using valid
  obtain ⟨κ,g⟩ := weaving dis u inj
  exact ⟨κ,g.inj,m.rated sep cover child prior g w⟩

end NR15.Flag.Ordered
