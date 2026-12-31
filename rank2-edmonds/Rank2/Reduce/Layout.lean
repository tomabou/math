import Rank2.Local.Clip
import Rank2.Internal.Embed

/-! A fixed list of slots, extended only into vacant positions. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m


structure Layout (m q : ℕ) where
  slot : Fin q → Option (Fin m)
  unique : ∀ {l l' i}, slot l = some i → slot l' = some i → l = l'

namespace Layout
variable {s t : Layout m q} {l o : Fin q} {z : Fin q → K} {α β : Fin 2}

def empty (m q : ℕ) : Layout m q where
  slot := fun _ => none
  unique := fun h => nomatch h

def area (s : Layout m q) := Finset.univ.filter fun i => ∃ l, s.slot l = some i

@[simp] theorem mem : i ∈ s.area ↔ ∃ l, s.slot l = some i := by simp [area]

@[simp] theorem empty_area : (empty m q).area = ∅ := by
  ext i; simp [empty]

def Extends (s t : Layout m q) := ∀ {l i}, s.slot l = some i → t.slot l = some i

theorem Extends.trans {u : Layout m q} (st : s.Extends t) (tu : t.Extends u) : s.Extends u :=
  fun h => tu (st h)

theorem Extends.mono (st : s.Extends t) : s.area ⊆ t.area := by
  intro i hi; obtain ⟨l,hl⟩ := mem.mp hi; exact mem.mpr ⟨l,st hl⟩

theorem vacant (h : s.area.card < q) : ∃ l, s.slot l = none := by
  classical
  by_contra! hn
  have ex : ∀ l, ∃ i, s.slot l = some i := fun l => Option.ne_none_iff_exists'.mp (hn l)
  choose f hf using ex
  have hi : Function.Injective f := by
    intro l o hl
    exact s.unique (hf l) (show s.slot o = some (f l) from hl.symm ▸ hf o)
  have hs : Finset.univ.image f ⊆ s.area := by
    intro i hx
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hx
    exact mem.mpr ⟨l,hf l⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at hc
  omega

def put (s : Layout m q) {l : Fin q} {i : Fin m} (hi : i ∉ s.area) : Layout m q where
  slot := fun k => if k = l then some i else s.slot k
  unique := by
    intro a b j ha hb
    split at ha <;> split at hb
    · exact ‹a = l›.trans ‹b = l›.symm
    · cases ha; exact False.elim (hi (mem.mpr ⟨_,hb⟩))
    · cases hb; exact False.elim (hi (mem.mpr ⟨_,ha⟩))
    · exact s.unique ha hb

theorem put_spec (hl : s.slot l = none) (hi : i ∉ s.area) :
    s.Extends (s.put (l:=l) hi) ∧ (s.put (l:=l) hi).area = insert i s.area := by
  constructor
  · intro k j hk
    have ne : k ≠ l := fun he => by subst k; simp [hl] at hk
    simp [put,ne,hk]
  · ext j
    simp only [mem,put,Finset.mem_insert]
    constructor
    · rintro ⟨k,hk⟩; split at hk
      · exact Or.inl (Option.some.inj hk).symm
      · exact Or.inr ⟨k,hk⟩
    · rintro (rfl | ⟨k,hk⟩)
      · exact ⟨l,by simp⟩
      · have ne : k ≠ l := fun he => by subst k; simp [hl] at hk
        exact ⟨k,by simp [ne,hk]⟩

theorem enlarge (s : Layout m q) (S : Area m) (h : (s.area ∪ S).card ≤ q) :
    ∃ t, s.Extends t ∧ t.area = s.area ∪ S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨s,fun e => e,by simp⟩
  | @insert i R _ ih =>
    rw [Finset.union_insert] at h ⊢
    obtain ⟨t,ht,rfl'⟩ := ih ((Finset.card_le_card (Finset.subset_insert _ _)).trans h)
    rw [←rfl'] at h ⊢
    by_cases hi : i ∈ t.area
    · exact ⟨t,ht,(Finset.insert_eq_of_mem hi).symm⟩
    rw [Finset.card_insert_of_notMem hi] at h
    obtain ⟨l,hl⟩ := vacant h
    exact ⟨_,ht.trans (put_spec hl hi).1,(put_spec hl hi).2⟩

end Layout
end Rank2.Local
