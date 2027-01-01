import FastLDMI.HI.Layout

/-!
# Matrix-side requirements of a label update

X consists of the newly labelled high vertices and Y is empty or the
new tip. The old table need only be preserved off X on the known set.
-/
namespace FastLDMI.HI
open LDMI Finset
variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B C : Board T I R K} {d : ℕ}
    {a c e f g i j r u v : V T I R} {X Y : Finset (V T I R)}
    {p : V T I R → V T I R}

structure Mutation (B C : Board T I R K) (X Y : Finset (V T I R)) : Prop where
  alt : Alt C.matrix
  stable : ∀ i ∈ B.known, i ∉ X → ∀ j ∈ B.known, j ∉ X → B.matrix i j = C.matrix i j
  boundary : ∀ i ∈ B.assigned, ∀ j ∉ B.assigned, Edge C.matrix i j →
    ∃ k ∉ B.assigned, Edge B.matrix i k
  silence : ∀ r ∈ Y, ∀ i ∈ B.known, i ∉ X → C.matrix r i = 0
  fixed : ∀ i ∈ B.assigned, i ∉ B.active → ∀ j, C.matrix i j = B.matrix i j

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem mutation_refl (alt : Alt B.matrix) (eq : C.matrix = B.matrix) :
    Mutation B C X ∅ :=
  ⟨eq.symm ▸ alt,fun _ _ _ _ _ _ => by rw [eq],
    fun _ _ j m e => ⟨j,m,by rwa [eq] at e⟩,by simp,fun _ _ _ _ => by rw [eq]⟩

namespace Layout
variable [Fintype I] [Fintype R]
variable (h : Layout B C d X Y c f p) (s : Mutation B C X Y)
include h s

theorem large (hi : i ∈ B.known) (n : i ∉ X) (no : j ∉ B.assigned)
    (edge : Edge C.matrix j i) (lab : j ∈ C.assigned) : d ≤ 2 * C.level j := by
  rw [h.assigned] at lab
  rcases mem_union.mp lab with a|a
  · exact h.high _ ((mem_union.mp a).resolve_left no)
  exact False.elim (edge (s.silence _ a _ hi n))

theorem advance : Advance B C d :=
  ⟨h.old,s.alt,h.inj,fun _ hi _ hj => h.order hi hj,fun _ hi _ hj => h.later hi hj,
    fun _ l => h.assignedOld l,h.oldlevel,h.oldmask,fun _ hi _ hj => h.ranked hi hj,
    fun _ hi _ hj => s.stable _ (h.old.marked hi) (disjoint_left.mp h.oldX hi)
      _ (h.old.marked hj) (disjoint_left.mp h.oldX hj),
    s.boundary,fun _ hi _ hj =>
      h.large s (h.old.marked hi) (disjoint_left.mp h.oldX hi) hj,s.fixed⟩

theorem gate (he : e ∈ B.heads) (n : e ∉ X) :
    Gate C.matrix C.rank (B.parent e) e (B.block e) := by
  apply (h.advance s).gate he
  · exact fun _ lab => (s.stable _ (h.old.marked lab) (disjoint_left.mp h.oldX lab)
      _ (B.mem_head.mp he).1 n).symm
  exact fun _ no => h.large s (B.mem_head.mp he).1 n no

end Layout
end FastLDMI.HI
