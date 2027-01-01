import FastLDMI.HI.Common

/-!
# Updating the table and the labels at an equal-exit contraction
-/
namespace FastLDMI.HI
open LDMI Finset
open scoped symmDiff

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] {B C : Board T I R K} {d : ℕ}
    {a b c e f g i u v x y z : V T I R} {H X Y P Q D L M : Finset (V T I R)}
    {j : R}

namespace Joint
variable (h : Joint B d u v c c P Q) (fresh : j ∉ B.used)
include h fresh

omit [Fintype I] [Fintype R] in
theorem separate_tip : Disjoint (P ∪ Q) ({tip j} : Finset (V T I R)) :=
  disjoint_singleton_right.mpr fun m => fresh (mem_tip.mp (B.mem_head.mp (h.heads m)).1)

theorem tie_level (m : i ∈ P ∪ Q) :
    (B.attach d u v c f (P ∪ Q) j).level i = d - B.level (B.parent i) := by
  have n : i ≠ tip j := fun eq => fresh (mem_tip.mp (eq ▸ (B.mem_head.mp (h.heads m)).1))
  exact (if_neg n).trans (if_pos m)

theorem tie_mark (m : i ∈ P ∪ Q) :
    (B.attach d u v c f (P ∪ Q) j).mask i = B.mask u ∆ B.mask v ∆ B.mask (B.parent i) := by
  have n : i ≠ tip j := fun eq => fresh (mem_tip.mp (eq ▸ (B.mem_head.mp (h.heads m)).1))
  exact (if_neg n).trans (if_pos m)

variable (hf : f ∈ P) (pf : B.parent f = c)
include hf pf

theorem tie_patch : Sparse B (B.attach d u v c f (P ∪ Q) j)
    (B.span (P ∪ Q)) (P ∪ Q) (bud j) (tip j) c f := by
  have m := mem_union_left Q hf
  have gate := (h.forest.outer _ (h.heads m)).link
  rw [pf] at gate
  have mem := B.into m gate.entrance
  have b : bud (T := T) (I := I) j ∉ B.known := fun k => fresh (mem_bud.mp k)
  have t : tip (T := T) (I := I) j ∉ B.known := fun k => fresh (mem_tip.mp k)
  refine ⟨⟨h.forest.alt,bud_ne_tip _ _,gate.edge,mem,h.off⟩,rfl,b,t,
    fun k => b (B.mem_span.mp k).1,fun k => t (B.mem_span.mp k).1,h.fork.left.start,
    fun _ hi ed => (h.touched hi ed).1,?_⟩
  intro i hi no outside
  by_contra edge
  have own := (B.mem_block.mp (h.forest.quiet _ hi no _ (h.forest.alt.flip edge))).2
  exact outside (B.mem_span.mpr ⟨h.forest.marked hi,own ▸ (B.mem_span.mp mem).2⟩)

variable (small : ∀ x, B.rank x < Fintype.card (V T I R))
include small

omit hf pf in
theorem tie_layout (f : V T I R) :
    Layout B (B.attach d u v c f (P ∪ Q) j) d (P ∪ Q) {tip j} c f B.parent := by
  have off : tip (T := T) (I := I) j ∉ B.assigned :=
    fun m => fresh (mem_tip.mp (h.forest.marked m))
  have no (i : V T I R) (m : i ∈ B.assigned) : i ≠ tip j := fun eq => off (eq ▸ m)
  have old := Forest.fresh_heads h.heads
  refine ⟨h.forest,small,h.tie_assigned fresh f,old,disjoint_singleton_right.mpr off,
    h.separate_tip fresh,?_,?_,?_,?_,?_,rfl⟩
  · exact fun _ m => (if_neg (no _ m)).trans (if_neg (disjoint_left.mp old m))
  · exact fun _ m => (if_neg (no _ m)).trans (if_neg (disjoint_left.mp old m))
  · intro i m
    rw [h.tie_level fresh m]
    exact Nat.sub_le ..
  · intro i m
    rw [h.tie_level fresh m]
    exact (h.forest.upper h.heads m).2
  intro i m
  exact ⟨h.forest.live h.fork.left.start,if_pos (mem_singleton.mp m)⟩

theorem tie_raised :
    Raised B (B.attach d u v c f (P ∪ Q) j) d (B.span (P ∪ Q)) (P ∪ Q)
      (bud j) (tip j) c f f B.parent := by
  have early := (h.forest.outer _ (h.fork.left.heads hf)).early
  rw [pf] at early
  exact ⟨h.tie_patch fresh hf pf,h.tie_layout fresh small f,early,fun _ m => h.interior m,
    fun _ m _ _ => h.first_touch m,(Board.mem_head _ |>.mp (h.tie_claim fresh f).enters).2⟩

theorem tie_publication :
    Publication B (B.attach d u v c f (P ∪ Q) j) d u v (P ∪ Q) {tip j} c f := by
  have r := h.tie_raised fresh hf pf small
  refine ⟨r.layout,r.mutation,h.hit,h.heads,fun _ m => h.first_later m,?_,
    fun _ m => h.tie_mark fresh m⟩
  intro i m
  rw [h.tie_level fresh m,Nat.sub_add_cancel (h.forest.upper h.heads m).1.le]

theorem tie_install :
    Install B (B.attach d u v c f (P ∪ Q) j)
      (insert (bud j) (insert (tip j) (B.span (P ∪ Q)))) (bud j) c d :=
  (h.tie_raised fresh hf pf small).install (h.tie_claim fresh f) rfl
    (h.tie_inactive fresh f) (h.forest.named_in h.heads)

end Joint
end FastLDMI.HI
