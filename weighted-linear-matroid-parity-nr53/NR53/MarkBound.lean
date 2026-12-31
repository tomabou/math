import NR53.ContactMask
import NR53.SwitchGuide

/-! An elementary laminar count, allowing duplicate traces on the marked leaves and also the empty trace. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Contacts
open Finset
variable {I H : Type} [DecidableEq I] {A : Finset (Finset I)} {M X Y : Finset I} {a i : I}

def Laminar (A : Finset (Finset I)) :=
  ∀ X ∈ A, ∀ Y ∈ A, ∀ i, i∈X → i∈Y → X ⊆ Y ∨ Y ⊆ X

def lost (A : Finset (Finset I)) (a : I) :=
  A.filter (fun X => a ∈ X ∧ X.erase a ∈ A)

theorem lost_sub (A : Finset (Finset I)) (a : I) : lost A a ⊆ A := filter_subset .. 

theorem Laminar.agree (h : Laminar A) (p : X ∈ lost A a) (q : Y ∈ lost A a)
    (l : X ⊆ Y) (r : X ≠ {a}) : X = Y := by
  obtain ⟨x,u,_⟩ := mem_filter.mp p
  obtain ⟨_,v,w⟩ := mem_filter.mp q
  have g : (X.erase a).Nonempty := by
    by_contra t
    exact r (by simpa [not_nonempty_iff_eq_empty.mp t] using (insert_erase u).symm)
  obtain ⟨i,k⟩ := g
  obtain ⟨e,z⟩ := mem_erase.mp k
  rcases h _ x _ w _ z (mem_erase.mpr ⟨e,l z⟩) with b|b
  · exact (notMem_erase _ _ (b u)).elim
  · refine Subset.antisymm l ?_
    intro j m
    by_cases n : j=a
    · exact n.symm ▸ u
    · exact b (mem_erase.mpr ⟨n,m⟩)

theorem Laminar.few (h : Laminar A) (a : I) : (lost A a).card ≤ 2 := by
  have l : ((lost A a).erase {a}).card ≤ 1 := by
    apply card_le_one.mpr
    intro X x Y y
    obtain ⟨p,q⟩ := mem_erase.mp x
    obtain ⟨r,s⟩ := mem_erase.mp y
    obtain ⟨b,c,_⟩ := mem_filter.mp q
    obtain ⟨d,e,_⟩ := mem_filter.mp s
    rcases h X b Y d a c e with f|f
    · exact h.agree q s f p
    · exact (h.agree s q f r).symm
  by_cases u : {a} ∈ lost A a
  · rw [card_erase_of_mem u] at l; omega
  · rw [erase_eq_of_notMem u] at l; omega

/-! Laminar traces on a set of m leaves have at most 2m+1 distinct values. The factor two for the side of the pivot is independent of the original tree height. -/
theorem safe_erase (A : Finset (Finset I)) (a : I) :
    Set.InjOn (fun X : Finset I => X.erase a) ↑(A \ lost A a) := by
  intro X x Y y e
  obtain ⟨p,b⟩ := mem_sdiff.mp x
  obtain ⟨q,c⟩ := mem_sdiff.mp y
  change X.erase a = Y.erase a at e
  by_cases u : a ∈ X <;> by_cases v : a ∈ Y
  · rw [← insert_erase u,e,insert_erase v]
  · rw [erase_eq_of_notMem v] at e
    exact (b (mem_filter.mpr ⟨p,u,e.symm ▸ q⟩)).elim
  · rw [erase_eq_of_notMem u] at e
    exact (c (mem_filter.mpr ⟨q,v,e ▸ p⟩)).elim
  · rwa [erase_eq_of_notMem u,erase_eq_of_notMem v] at e

theorem Laminar.count (h : Laminar A) (m : ∀ X ∈ A, X ⊆ M) :
    A.card ≤ 2*M.card+1 := by
  induction M using Finset.induction_on generalizing A with
  | empty =>
    simpa using card_le_card (show A ⊆ {∅} from fun X p => by simp [subset_empty.mp (m _ p)])
  | @insert a M g ih =>
    let B := (A \ lost A a).image (fun X => X.erase a)
    have n : Laminar B := by
      intro X x Y y i w r
      obtain ⟨U,u,rfl⟩ := mem_image.mp x
      obtain ⟨V,v,rfl⟩ := mem_image.mp y
      rcases h U (mem_sdiff.mp u).1 V (mem_sdiff.mp v).1 i (mem_erase.mp w).2
          (mem_erase.mp r).2 with e|e
      · exact .inl (erase_subset_erase _ e)
      · exact .inr (erase_subset_erase _ e)
    have b := ih n (by
      intro X x i l
      obtain ⟨Y,y,rfl⟩ := mem_image.mp x
      obtain ⟨e,v⟩ := mem_erase.mp l
      exact (mem_insert.mp (m _ (mem_sdiff.mp y).1 v)).resolve_left e)
    have w : B.card = (A \ lost A a).card := card_image_iff.mpr (safe_erase A a)
    have y := h.few a
    have := card_sdiff_add_card_eq_card (lost_sub A a)
    rw [card_insert_of_notMem g]
    omega

/-! Same-mark containment paths. Local side changes go only from true to false, so equal endpoints force a single pivot on the entire path. -/
section
variable [Fintype I] {S : H → Finset I} {p : H → I} {side : I → Bool} {x y z : H}

section

def Edge (S : H → Finset I) (x y : H) :=
  S x ⊂ S y ∧ ¬∃ z, S x ⊂ S z ∧ S z ⊂ S y

def Holds (p : H → I) (side : I → Bool) (x y : H) :=
  p x = p y ∨ (side (p x) = true ∧ side (p y) = false)

def stamp (S : H → Finset I) (M : Finset I) (p : H → I) (side : I → Bool) (x : H) :=
  (S x ∩ M,side (p x))

structure Marked (S : H → Finset I) (M : Finset I) (p : H → I) (side : I → Bool)
    : Prop extends Tree S where
  present : ∀ x, (S x ∩ M).Nonempty
  change : ∀ x y, Edge S x y → S x ∩ M = S y ∩ M → Holds p side x y

namespace Marked

variable (h : Marked S M p side)
include h

end Marked

end

/-! The marked trace plus the side of the pivot gives at most 4m+2 classes. Each class is an uninterrupted path with a common pivot. -/
section
variable [Fintype H]

def classes (S : H → Finset I) (M : Finset I) (p : H → I) (side : I → Bool) :=
  univ.image (stamp S M p side)

namespace Marked

variable (h : Marked S M p side)
include h

end Marked

end

end

end NR53.Contacts
