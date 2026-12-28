import GMP.Structures.Chain
import Mathlib.Data.List.Nodup

/-!
# A family of dynamic buckets

The logical order is newest first. A label owns its slot while present.
An unused slot points to itself. Bucket k has header M+k, so a direct
array suffices for both the items and the group names. This representation
has no predecessor searches.
-/

namespace GMP.Structures.Rings

open GMP.Cost List

variable {R : Type}

def group (slot key : R → ℕ) (xs : List R) (k : ℕ) : List ℕ :=
  (xs.filter fun x => key x == k).map slot

structure Layout (M B : ℕ) (slot key : R → ℕ) (xs : List R) (σ : Equiv.Perm ℕ) :
    Prop where
  good : ∀ x ∈ xs, slot x < M ∧ key x < B
  nodup : (xs.map slot).Nodup
  free : ∀ i < M, i ∉ xs.map slot → σ i = i
  bucket : ∀ k < B, Circular σ (M+k) (group slot key xs k)

variable {M B i k : ℕ} {slot key : R → ℕ} {xs l r : List R} {x : R}
    {σ : Equiv.Perm ℕ}

theorem empty_layout (M B : ℕ) (slot key : R → ℕ) :
    Layout M B slot key [] (Equiv.refl ℕ) :=
  ⟨by simp,by simp,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem group_sub : group slot key xs k <+ xs.map slot :=
  List.filter_sublist.map _

theorem group_append :
    group slot key (l++r) k = group slot key l k ++ group slot key r k := by
  simp [group,List.filter_append]

theorem group_cons : group slot key (x::xs) k =
    if key x = k then slot x :: group slot key xs k else group slot key xs k := by
  by_cases h : key x = k <;> simp [group,h]

namespace Layout

theorem slots (h : Layout M B slot key xs σ) (hi : i ∈ xs.map slot) : i < M := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  exact (h.good _ hx).1

theorem no_header (h : Layout M B slot key xs σ) (k : ℕ) : M+k ∉ xs.map slot :=
  fun e => by have := h.slots e; omega

theorem fresh (h : Layout M B slot key xs σ) (x : R) (small : slot x < M)
    (has : key x < B) (absent : slot x ∉ xs.map slot) :
    Layout M B slot key (x::xs) (relink σ (M+key x) (slot x)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.forall_mem_cons]
    exact ⟨⟨small,has⟩,h.good⟩
  · rw [List.map_cons,List.nodup_cons]
    exact ⟨absent,h.nodup⟩
  · intro i hi e
    simp only [List.map_cons,List.mem_cons,not_or] at e
    rw [relink_other (by omega) e.1,h.free _ hi e.2]
  · intro k hk
    rw [group_cons]
    split
    · next eq =>
      subst k
      exact (h.bucket _ has).insert (h.free _ small absent)
        (fun he => h.no_header (key x) (group_sub.subset he)) (fun he => absent (group_sub.subset he))
    · next ne =>
      apply (h.bucket _ hk).transfer
      · exact relink_other (by omega) (by omega)
      intro i hi
      have mem := group_sub.subset hi
      exact relink_other (by have := h.slots mem; omega) (fun eq => absent (eq ▸ mem))

theorem remove (h : Layout M B slot key (l++x::r) σ) :
    Layout M B slot key (l++r) (relink σ (σ.symm (slot x)) (slot x)) := by
  have sub : l++r <+ l++x::r := List.Sublist.append_left
    (List.sublist_cons_of_sublist x (List.Sublist.refl r)) _
  have nd := h.nodup
  rw [List.map_append,List.map_cons] at nd
  have other : slot x ∉ (l++r).map slot := by
    intro he
    rw [List.map_append] at he
    have nr := (List.nodup_append.mp nd).2
    rcases List.mem_append.mp he with y|y
    · exact nr.2 _ y _ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp nr.1).1 y
  refine ⟨fun y hy => h.good y (sub.subset hy),h.nodup.sublist (sub.map slot),?_,?_⟩
  · intro i hi missed
    by_cases e : i = slot x
    · rw [e,isolate]
    have old : i ∉ (l++x::r).map slot := by
      simpa [e] using missed
    have eq := h.free i hi old
    rw [removed_ne (by rwa [eq]) e,eq]
  · intro k hk
    have old := h.bucket _ hk
    rw [group_append,group_cons] at old
    rw [group_append]
    have top := h.no_header k
    have small := (h.good x (by simp)).1
    split at old
    · apply old.remove
      apply List.nodup_cons.mpr
      constructor
      · intro hi
        apply top
        have subg : group slot key (l++x::r) k <+ _ := group_sub
        apply subg.subset
        rw [group_append,group_cons,ite_eq_left (by assumption)]
        exact hi
      · have subg : group slot key (l++x::r) k <+ _ := group_sub
        rw [group_append,group_cons,ite_eq_left (by assumption)] at subg
        exact h.nodup.sublist subg
    · apply old.untouched
      · rw [← group_append]
        rw [List.mem_cons,not_or]; exact ⟨by omega,fun a => other (group_sub.subset a)⟩
      · omega

end Layout
end GMP.Structures.Rings
