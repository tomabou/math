import GeneralMatching.Assign.Room
import GeneralMatching.Problem

/-! 有限集合を重複なしの明示的なリストで表す。並び順は実行結果による。 -/
namespace GM
open Finset

structure Catalog {α : Type} (S : Nodes) (row : ℕ → α) (l : List α) : Prop where
  order : ∃ t : List ℕ, t.Nodup ∧ t.toFinset = S ∧ l = t.map row

variable {α β γ : Type} {S T : Nodes} {row : ℕ → α} {t : List ℕ} {l : List α}

namespace Catalog

theorem ids (h : t.Nodup) : Catalog t.toFinset id t :=
  ⟨t,h,rfl,(List.map_id t).symm⟩

theorem range (n : ℕ) : Catalog (Finset.range n) id (List.range n) :=
  ⟨List.range n,List.nodup_range,by ext; simp,(List.map_id _).symm⟩

theorem map (h : Catalog S row l) (f : α → β) : Catalog S (fun i => f (row i)) (l.map f) := by
  obtain ⟨t,ht,eq,rfl⟩ := h.order
  exact ⟨t,ht,eq,List.map_map⟩

theorem map_eq {f : α → β} {g : ℕ → β} (h : Catalog S row l)
    (eq : ∀ i ∈ S, f (row i) = g i) : Catalog S g (l.map f) := by
  obtain ⟨t,ht,rfl,rfl⟩ := h.order
  refine ⟨t,ht,rfl,?_⟩
  rw [List.map_map]
  exact List.map_congr_left (fun i hi => eq i (List.mem_toFinset.mpr hi))

theorem mem (h : Catalog S row l) {x : α} : x ∈ l ↔ ∃ i ∈ S, row i = x := by
  obtain ⟨t,_,rfl,rfl⟩ := h.order
  simp

theorem get (h : Catalog S row l) {i : ℕ} (hi : i ∈ S) : row i ∈ l :=
  h.mem.mpr ⟨_,hi,rfl⟩

theorem length (h : Catalog S row l) : l.length = S.card := by
  obtain ⟨t,ht,rfl,rfl⟩ := h.order
  rw [List.length_map,List.toFinset_card_of_nodup ht]

theorem nodup (h : Catalog S row l) (inj : Set.InjOn row S) : l.Nodup := by
  obtain ⟨t,ht,rfl,rfl⟩ := h.order
  exact List.Nodup.map_on (fun i hi j hj => inj (List.mem_toFinset.mpr hi)
    (List.mem_toFinset.mpr hj)) ht

theorem indices (h : Catalog S id t) : t.Nodup ∧ t.toFinset = S := by
  obtain ⟨s,hs,rfl,rfl⟩ := h.order
  simp [hs]

theorem sum [AddCommMonoid β] (h : Catalog S row l) (f : α → β) :
    (l.map f).sum = ∑ i ∈ S, f (row i) := by
  obtain ⟨t,ht,rfl,rfl⟩ := h.order
  rw [List.map_map,List.sum_toFinset _ ht]
  rfl

theorem restrict (h : Catalog S row l) (p : α → Bool) :
    Catalog (S.filter fun i => p (row i)) row (l.filter p) := by
  obtain ⟨t,ht,rfl,rfl⟩ := h.order
  refine ⟨t.filter (p ∘ row),ht.filter _,?_,?_⟩
  · ext i; simp
  · simp [List.filter_map]

theorem append (h : Catalog S row l) {r : List α} (g : Catalog T row r)
    (dis : Disjoint S T) : Catalog (S ∪ T) row (l ++ r) := by
  obtain ⟨t,ht,rfl,rfl⟩ := h.order
  obtain ⟨s,hs,rfl,rfl⟩ := g.order
  have hl : t.Disjoint s :=
    fun _ ha hb => disjoint_left.mp dis (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  exact ⟨t++s,ht.append hs hl,List.toFinset_append, List.map_append.symm⟩

theorem bound {q : ℕ} (h : Catalog S row l) (hs : ∀ i ∈ S, i < q) : l.length ≤ q := by
  rw [h.length,←card_range q]
  exact card_le_card fun i hi => mem_range.mpr (hs i hi)

end Catalog
end GM
