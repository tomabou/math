import FastLDMI.HI.Tie

/-!
# Replacing the first parent of both branches by the new tip

The gate at a first entrance moves to the new tip, which has the old
parent's level and mask. All deeper gates keep their original parents.
Thus every pre-existing exit can extend the two-position base route.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d : ℕ}
    {c e f g i u v x y z : V T I R} {H X Y P Q D L M : Finset (V T I R)}
    {j : R}

namespace Joint
variable (h : Joint B d u v c c P Q)
    (r : Raised B C d (B.span (P ∪ Q)) (P ∪ Q) (bud j) (tip j) c f f B.parent)
    (bits : C.mask (tip j) = B.mask c)
include h

omit [Fintype I] [Fintype R] in
theorem later_parent (m : x ∈ P ∪ Q) (ne : B.parent x ≠ c) :
    B.rank c < B.height x :=
  lt_of_le_of_ne (h.after m rfl) (fun eq => ne (h.forest.ranks eq.symm))

include r
theorem shifted_gate (m : x ∈ P ∪ Q) : Gate C.matrix C.rank (reroute c (tip j) (B.parent x))
    x (B.block x) := by
  unfold reroute
  split
  · exact r.tip_gate (h.heads m) (B.into m) ‹_›
  exact r.inner_gate (h.heads m) (h.forest.named_in h.heads m) (h.later_parent m ‹_›)

theorem monotone (m : x ∈ P ∪ Q) (n : y ∈ P ∪ Q) (lt : B.height x < B.height y) :
    C.rank (reroute c (tip j) (B.parent x)) < C.rank (reroute c (tip j) (B.parent y)) := by
  have ne : B.parent y ≠ c := fun eq =>
    lt.not_ge ((congrArg B.rank eq).le.trans (h.after m rfl))
  rw [reroute,reroute,if_neg ne]
  have lab := h.forest.live (h.forest.outer _ (h.heads n)).parent
  split
  · exact r.layout.inserted (mem_singleton_self _) lab (h.later_parent n ne)
  exact r.layout.older (h.forest.live (h.forest.outer _ (h.heads m)).parent) lab lt

include bits

theorem anchor (m : x ∈ P ∪ Q) :
    Anchor B C (insert (bud j) (insert (tip j) (B.span (P ∪ Q)))) c x
      (reroute c (tip j) (B.parent x)) := by
  have hit := (h.shifted_gate r m).edge
  unfold reroute at hit ⊢
  by_cases q : B.parent x = c
  · rw [if_pos q] at hit ⊢
    exact ⟨mem_insert_of_mem (mem_insert_self ..),r.active,r.later,
      by rw [q]; exact r.later.le,hit,by rw [q,r.same],by rw [q,bits]⟩
  rw [if_neg q] at hit ⊢
  have ne := q
  have lab := h.forest.live (h.forest.outer _ (h.heads m)).parent
  exact ⟨mem_insert_of_mem (mem_insert_of_mem (h.other_parent m rfl ne)),
    r.layout.assignedOld lab,r.layout.older r.assigned lab (h.later_parent m ne),
    le_rfl,hit,r.layout.oldlevel _ lab,r.layout.oldmask _ lab⟩

theorem transfer :
    Pass B (P ∪ Q) C.toFrame d B.used (reroute c (tip j)) := by
  constructor
  · intro i hi
    exact if_neg (show i ≠ c from fun eq => h.off (eq ▸ hi))
  intro e he i hi act
  have gate := h.shifted_gate r he
  have anc := h.anchor r bits he
  apply r.advance.route (h.heads he) gate _ anc.level anc.bits hi act
  intro x hx ne
  unfold reroute
  split
  · exact r.bound (B.into he hx)
  exact r.advance.late (h.heads he) hx ne

theorem side (sub : X ⊆ P ∪ Q) (br : Branch B c i X) (nonempty : X.Nonempty) :
    ∃ D ⊆ ({bud j,tip j} : Finset (V T I R)),
      Wing B d C.toFrame B.used (reroute c (tip j)) c (bud j) c i D X := by
  have pass := (h.transfer r bits).restrict sub
  refine ⟨_,Subset.rfl,br,pass,?_,?_,pass.fixed _ (br.inside h.forest br.finish nonempty)⟩
  · rw [reroute,if_pos rfl]
    exact r.start bits
  have dis : Disjoint ({bud j,tip j} : Finset (V T I R)) B.known :=
    disjoint_insert_left.mpr ⟨r.patch.bud,disjoint_singleton_left.mpr r.patch.tip⟩
  exact dis.mono_right (filter_subset ..)

end Joint
end FastLDMI.HI
