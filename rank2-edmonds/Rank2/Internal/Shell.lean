import Rank2.Internal.Layer
import Rank2.Internal.Parts

/-! Replace a layer inside a split side by its first vertices.
Their priority parents survive verbatim. A nontrivial split of the
reduced table entirely inside the set of representatives would
lift, contradicting maximality of the layer. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {V A : Type} [Monoid A] {G : Web V A}
    {p : Priority G} {P Q R S T U : Set V} {B : V → Set V} {r t x y i j : V}

structure Shell (p : Priority G) (i j : V) (P R : Set V) (B : V → Set V) : Prop where
  base : p.Base i j P
  split : G.Split P
  layer : Layer p (P \ {i}) R B

namespace Shell

theorem lo (h : Shell p i j P R B) : i ∉ R := fun hi => (h.layer.heads hi).2 rfl

theorem hi (h : Shell p i j P R B) : j ∉ R :=
  fun hj => h.base.outside (h.layer.heads hj).1

theorem parent (h : Shell p i j P R B) (hr : r ∈ R) : p.parent r ∈ rim i j R := by
  have hp := h.base
  have hb := h.layer.base _ hr
  have hm := (h.layer.heads hr).1
  by_cases hh : p.parent r ∈ P
  · by_cases he : p.parent r = i
    · exact .inr (.inl he)
    obtain ⟨t,ht,hy⟩ := h.layer.cover (show p.parent r ∈ P \ {i} from ⟨hh,he⟩)
    have hn : r ∉ B t := by
      intro hh
      have he := h.layer.unique _ hr _ ht ⟨r,hb.mem,hh⟩
      subst t
      exact hb.outside hy
    have ht' := (h.layer.base _ ht).border (h.layer.split _ ht) hy hn (G.symm hb.edge)
    have he := p.inj (le_antisymm (p.least r t (hp.ne hm) (G.symm ht'.2))
      (h.layer.before ht hy))
    exact .inr (.inr (he.symm ▸ ht))
  exact .inl (hp.common h.split hm (hp.border h.split hm hh hb.edge).1)

theorem parent_closed (h : Shell p i j P R B) (hx : x ∈ rim i j R) (hn : x ≠ j) :
    p.parent x ∈ rim i j R ∧ p.rank (p.parent x) < p.rank x ∧ G.edge x (p.parent x) := by
  rcases hx with rfl|rfl|hr
  · contradiction
  · exact ⟨.inl h.base.exit,p.step _ (h.base.ne h.base.mem)⟩
  · exact ⟨h.parent hr,p.step _ (h.base.ne (h.layer.heads hr).1)⟩

theorem connected (h : Shell p i j P R B) (hs : S ⊆ rim i j R) (hn : S.Nonempty)
    (hj : j ∉ S) : Touch G S (rim i j R \ S) := by
  obtain ⟨x,hx,hm⟩ := p.exists_first hn
  obtain ⟨hy,hl,he⟩ := h.parent_closed (hs hx) (fun e => hj (e ▸ hx))
  exact ⟨x,hx,p.parent x,⟨hy,fun hh => hl.not_ge (hm _ hh)⟩,he⟩

theorem linked (h : Shell p i j P R B) : Linked G (rim i j R) := by
  intro S hs hn ht
  by_cases hj : j ∈ S
  · have hh := h.connected Set.sdiff_subset ht (fun h => h.2 hj)
    exact hh.symm.mono (fun _ hx => by
      by_contra he
      exact hx.2 ⟨hx.1,he⟩) Set.Subset.rfl
  exact h.connected hs hn hj

theorem project_ext (h : Shell p i j P R B) (hs : S ⊆ R) :
    Projects G (expand B S)ᶜ (rim i j R \ S) (expand B S) := by
  have hsub : expand B S ⊆ P := (h.layer.part hs).trans Set.sdiff_subset
  have hi : i ∈ rim i j R \ S := ⟨.inr (.inl rfl),fun he => h.lo (hs he)⟩
  have hj : j ∈ rim i j R \ S := ⟨.inl rfl,fun he => h.hi (hs he)⟩
  intro x hx
  by_cases hp : x ∈ P
  · by_cases he : x = i
    · subst x; exact ⟨i,hi,j,h.base.edge,fun y _ => Web.fits_row h.base.edge _⟩
    obtain ⟨t,ht,hy⟩ := h.layer.cover (show x ∈ P \ {i} from ⟨hp,he⟩)
    have hn : t ∉ S := fun hh => hx ⟨t,hh,hy⟩
    have hb := h.layer.base _ ht
    refine ⟨t,⟨.inr (.inr ht),hn⟩,p.parent t,hb.edge,?_⟩
    intro y hy'
    exact h.layer.split _ ht _ hb.mem _ hb.outside hb.edge x hy y
      (fun hh => h.layer.other hs ht hh hn hy')
  exact ⟨j,hj,i,G.symm h.base.edge,fun y hy =>
    (h.split _ h.base.mem _ h.base.outside h.base.edge y (hsub hy) x hp).transpose h.base.edge⟩

theorem project_sub (h : Shell p i j P R B) (hs : S ⊆ R) :
    rim i j R \ S ⊆ (expand B S)ᶜ := by
  rintro x ⟨(rfl|rfl|hx),hn⟩
  · exact fun he => h.base.outside (h.layer.part hs he).1
  · exact fun he => (h.layer.part hs he).2 rfl
  · exact h.layer.other hs hx (h.layer.first hx) hn

theorem lift (h : Shell p i j P R B) (hs : S ⊆ R) (hn : S.Nonempty)
    (hb : G.Between S (rim i j R \ S)) : G.Split (expand B S) := by
  have he := h.connected (S := S) (fun _ hx => .inr (.inr (hs hx))) hn
    (fun hh => h.hi (hs hh))
  exact (h.layer.project hs).lift (h.project_ext hs) (h.layer.small hs) (h.project_sub hs) he hb

theorem central (h : Shell p i j P R B) : Central G i j R := by
  refine ⟨h.base.edge,h.lo,h.hi,h.linked,?_⟩
  intro S hs hb x hx y hy
  have hm := h.lift hs ⟨x,hx⟩ hb
  obtain ⟨t,ht,hh⟩ := h.layer.maximal (expand B S) (h.layer.part hs) hm
    ⟨x,h.layer.small hs hx⟩
  have he (u) (hu : u ∈ S) : u = t :=
    h.layer.unique _ (hs hu) _ ht ⟨u,h.layer.first (hs hu),hh (h.layer.small hs hu)⟩
  exact (he x hx).trans (he y hy).symm

end Shell
end Rank2.Internal.Cut

