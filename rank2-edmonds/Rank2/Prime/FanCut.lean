import Rank2.Prime.Fan

/-! Converting a rectangular boundary on one side into a split. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Fan

variable {V L : Type} {E : V → V → Prop} {B : V → Prop} {f : V → V → L}
    {x y z a b u v w : V}

def Touch (E : V → V → Prop) (C : V → Prop) (a : V) := ∃ v, C v ∧ E v a
def Span (E : V → V → Prop) (C : V → Prop) : Set V := {v | C v ∨ Touch E C v}

variable {C : V → Prop}

theorem Good.reside (h : Good E B f) (hc : ∀ ⦃v⦄, C v → B v) (hu : B u) (hn : ¬ C u) :
    u ∉ Span E C := by
  rintro (e|⟨v,hv,e⟩)
  · exact hn e
  · exact (h.side e).mp (hc hv) hu

/-- In a proper one-sided set with a rectangular boundary the other side has at
most one outside vertex. -/
theorem Good.boundary (h : Good E B f) (hv : C v)
    (hub : ∀ ⦃a b w u⦄, Touch E C a → Touch E C b → E w a → ¬C w →
      E u b → ¬C u → E w b) : (Span E C)ᶜ.Subsingleton := by
  let S := Span E C
  have bridge : ∀ i ∈ S, ∀ j ∈ Sᶜ, E i j → Touch E C i ∧ ¬C j := by
    intro i hi j hj e
    exact ⟨Or.resolve_left hi (fun h' => hj (.inr ⟨i,h',e⟩)),fun h' => hj (.inl h')⟩
  have r : Naji.Rectangle E S Sᶜ := by
    intro i hi j hj e a ha b hb
    obtain ⟨ti,cj⟩ := bridge i hi j hj e
    constructor
    · intro f'
      obtain ⟨ta,cb⟩ := bridge a ha b hb f'
      exact ⟨h.prime.symm (hub ti ta (h.prime.symm e) cj (h.prime.symm f') cb),
        h.prime.symm (hub ta ti (h.prime.symm f') cb (h.prime.symm e) cj)⟩
    · rintro ⟨g,d⟩
      obtain ⟨ta,-⟩ := bridge a ha j hj g
      obtain ⟨-,cb⟩ := bridge i hi b hb d
      exact h.prime.symm (hub ti ta (h.prime.symm d) cb (h.prime.symm g) cj)
  rcases h.prime.simple S r with hs|hs
  · obtain ⟨w,e⟩ := h.prime.has v
    exact (h.prime.ne e (hs (.inl hv) (.inr ⟨v,hv,e⟩))).elim
  · exact hs

theorem Good.cut (h : Good E B f) (hc : ∀ ⦃v⦄, C v → B v) (hv : C v)
    (hx : B x) (hy : B y) (hxy : x ≠ y) (nx : ¬ C x) (ny : ¬ C y)
    (hub : ∀ ⦃a b w u⦄, Touch E C a → Touch E C b → E w a → ¬C w →
      E u b → ¬C u → E w b) : False :=
  hxy (h.boundary hv hub (h.reside hc hx nx) (h.reside hc hy ny))

end Fan

end Rank2.Prime
