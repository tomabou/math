import GeneralMatching.Blossom.Loop

/-! 閉路の頂点を新しい一つの根で置き換える。共通祖先だけが外との親辺を保つ。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}
variable {p q r : Road}

def joinTo (S : Nodes) (z i : ℕ) := if i ∈ S then z else i

structure Merge (B B' : Board) (S : Nodes) (z : ℕ) : Prop where
  roots : B'.R = insert z (B.R \ S)
  sub : S ⊆ B.R
  new : z ∉ B.R
  image : ∀ i e j, Arc B i e j → joinTo S z i ≠ joinTo S z j →
    Arc B' (joinTo S z i) e (joinTo S z j)

structure Shrink (B : Board) (s : Paint) (S : Nodes) (a : ℕ) : Prop where
  base : a ∈ S
  top : a ∈ light B s
  busy : ∀ i ∈ S, ¬Far s i
  same : ∀ {i j f e k}, Hop B s i j f e k → (j ∈ S ↔ i ∈ S ∧ i ≠ a)
  parent : ∀ {i j f e k}, Hop B s i j f e k → j ∈ S → k ∈ S

theorem Pivot.loop_sub (h : Pivot B s i j a a p q) : circle a p q ⊆ B.R :=
  insert_subset (mem_light.mp h.left.endAt).1 (union_subset h.left.zone_sub h.right.zone_sub)

theorem Trail.busy (h : Trail B s i p a) (hx : x ∈ zone p) : ¬ Far s x := by
  intro hf
  rcases mem_union.mp hx with w|w
  · exact (mem_light.mp (mem_sdiff.mp (h.cover w)).1).2.ne_far hf rfl
  · exact (mem_dark.mp (h.under w)).2.ne_far hf rfl

theorem Trail.entered (h : Trail B s i p a) (w : Hop B s x j f e k) (hj : j ∈ zone p) :
    k ∈ zone p ∨ k = a := by
  rcases mem_union.mp hj with z|z
  · exact (not_outer w.inner (mem_light.mp (mem_sdiff.mp (h.cover z)).1).2).elim
  obtain ⟨_,_,_,_,u,_,r⟩ := h.atFoot ((h.hop_iff w).mpr z)
  rw [← (u.unique w).2.2.2]
  exact r.imp_left (fun t => mem_union_left _ t)

theorem Trail.across (h : Trail B s i p a) (w : Hop B s x j f e k) :
    j ∈ zone p ↔ x ∈ zone p := by
  have hn : j ∉ feet p := fun hj => not_outer w.inner (mem_light.mp (mem_sdiff.mp (h.cover hj)).1).2
  have n : x ∉ sites p := fun hx => not_outer (mem_dark.mp (h.under hx)).2 w.outer
  rw [zone,mem_union,mem_union,←h.hop_iff w]
  tauto

theorem Pivot.shrink (h : Pivot B s i j a a p q) (l : Forest B s) :
    Shrink B s (circle a p q) a := by
  have top := (mem_light.mp h.left.endAt).2
  refine ⟨mem_insert_self ..,h.left.endAt,?_,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact fun t => top.ne_far t rfl
    exact (mem_union.mp hx).elim h.left.busy h.right.busy
  · intro x j f e k w
    have ne : j ≠ a := fun he => not_outer w.inner (he.symm ▸ top)
    have n : x ∈ zone p → x ≠ a := fun ht he => h.left.end_free l (he ▸ ht)
    have m : x ∈ zone q → x ≠ a := fun ht he => h.right.end_free l (he ▸ ht)
    simp only [circle,mem_insert,mem_union,h.left.across w,h.right.across w]
    tauto
  · intro x j f e k w hj
    rcases mem_insert.mp hj with eq|hj
    · exact (not_outer w.inner (eq.symm ▸ top)).elim
    rcases mem_union.mp hj with ha|hb
    · exact mem_insert.mpr ((h.left.entered w ha).symm.imp_right fun y => mem_union_left _ y)
    · exact mem_insert.mpr ((h.right.entered w hb).symm.imp_right fun y => mem_union_right _ y)

theorem Pivot.starter (p : Pivot B s x j a a q r) (hi : i ∈ circle a q r)
    (hr : i ∈ B.R) (start_i : s i = start) :
    i = a := by
  have miss {u y} (t : Trail B s u y a) : i ∉ zone y := by
    intro m
    rcases mem_union.mp m with v|v
    · exact (mem_sdiff.mp (t.cover v)).2 (mem_free.mpr ⟨hr,start_i⟩)
    · exact not_outer (mem_dark.mp (t.under v)).2 (outer_iff.mpr (.inl start_i))
  exact (mem_insert.mp hi).resolve_right (fun m => (mem_union.mp m).elim (miss p.left) (miss p.right))

end
end GM.Search

