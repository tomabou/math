import GMP.Cluster.Rake.Volume
import GMP.Cluster.Rake.Round

/-!
# A constant fraction of the active tree disappears each round

At the end of a proper round, an old unary slot must point at a new
child. Every old leaf, except the sole remaining slot, must have a
new parent. The number of active slots is therefore at most eight
times the number of records created in the round.
-/

namespace GMP.Cluster.Rake

open Finset

def newSlots (N b : ℕ) (a : Slots) :=
  (vertices N a).filter fun x => b < (a x).id

variable {N b c x y : ℕ} {a : Slots}

theorem Arbor.newSlot (h : Arbor N a) :
    x ∈ newSlots N b a ↔ Live a x ∧ b < (a x).id := by
  rw [newSlots,mem_filter,h.member]

theorem Indexed.freshCount (h : Indexed N c a) (b : ℕ) :
    (newSlots N b a).card ≤ c-b := by
  have fit (x : ℕ) (hx : x ∈ newSlots N b a) : (a x).id ∈ Ioc b c :=
    mem_Ioc.mpr ⟨(h.newSlot.mp hx).2,h.cap x (h.newSlot.mp hx).1⟩
  have le := card_le_card_of_injOn (fun x => (a x).id) (s := newSlots N b a)
    (t := Ioc b c) (fun x hx => fit x hx)
    (fun x hx y hy => h.injective _ (h.newSlot.mp hx).1 _ (h.newSlot.mp hy).1)
  simpa using le

theorem Round.maximal (r : Round b 0 a) (h : Arbor N a) (p : Legal a x y) :
    b < (a x).id ∨ b < (a y).id := by
  by_contra! no
  exact r.scanned x (h.bound _ p.child.1).1 y ⟨p,no.1,no.2⟩

theorem Round.unary_bound (r : Round b 0 a) (h : Arbor N a) :
    (unary N a).card ≤ 2*(newSlots N b a).card := by
  let old := (unary N a).filter fun x => (a x).id ≤ b
  let new := newSlots N b a
  have edge (x) (hx : x ∈ old) : Child a x (a x).left := by
    obtain ⟨live,pos,_⟩ := h.single.mp (mem_filter.mp hx).1
    exact ⟨live,pos,.inl rfl⟩
  have reach (x) (hx : x ∈ old) : (a x).left ∈ new := by
    obtain ⟨u,prior⟩ := mem_filter.mp hx
    have legal : Legal a x (a x).left :=
      ⟨edge _ hx,fun ne => (ne (h.single.mp u).2.2).elim⟩
    exact h.newSlot.mpr ⟨(h.below _ _ (edge _ hx)).2,(r.maximal h legal).resolve_left prior.not_gt⟩
  have size : old.card ≤ new.card := by
    apply card_le_card_of_injOn (fun x => (a x).left) (fun x hx => reach x hx)
    intro x hx y hy eq
    change (a x).left = (a y).left at eq
    exact h.unique _ _ _ (edge _ hx) (eq.symm ▸ edge _ hy)
  have subset : unary N a ⊆ old ∪ new := by
    intro x hx
    rcases le_or_gt (a x).id b with past|fresh
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,past⟩)
    exact mem_union_right _ (h.newSlot.mpr ⟨(h.single.mp hx).1,fresh⟩)
  have := (card_le_card subset).trans (card_union_le old new)
  change _ ≤ 2*new.card
  omega

theorem Round.leaf_bound (r : Round b 0 a) (h : Arbor N a) (many : 1 < count N a) :
    (leaves N a).card ≤ 3*(newSlots N b a).card := by
  let new := newSlots N b a
  let L := new.image fun x => (a x).left
  let R := new.image fun x => (a x).right
  have subset : leaves N a ⊆ new ∪ L ∪ R := by
    intro y hy
    obtain ⟨ly,leaf⟩ := h.leaf.mp hy
    by_cases old : (a y).id ≤ b
    · have gt : 1 < y := by
        rcases (h.bound _ ly).1.eq_or_lt with rfl|lt
        · exact (many.ne' (h.root_only leaf)).elim
        exact lt
      obtain ⟨x,edge⟩ := h.above _ ly gt
      have live : x ∈ new := h.newSlot.mpr
        ⟨edge.1,(r.maximal h ⟨edge,fun _ => leaf⟩).resolve_right old.not_gt⟩
      rcases edge.2.2 with l|p
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x,live,l.symm⟩))
      exact mem_union_right _ (mem_image.mpr ⟨x,live,p.symm⟩)
    exact mem_union_left _ (mem_union_left _ (h.newSlot.mpr ⟨ly,not_le.mp old⟩))
  have h₁ := (card_le_card subset).trans (card_union_le (new ∪ L) R)
  have h₂ := card_union_le new L
  have h₃ : L.card ≤ new.card := card_image_le
  have h₄ : R.card ≤ new.card := card_image_le
  change _ ≤ 3*new.card
  omega

theorem Round.shrink (r : Round b 0 a) (h : Indexed N c a) (many : 1 < count N a) :
    count N a ≤ 8*(c-b) := by
  have f := h.formula
  have u := r.unary_bound h.toArbor
  have l := r.leaf_bound h.toArbor many
  have t := h.freshCount b
  omega

end GMP.Cluster.Rake
