import FastLDMI.HI.Traverse
import FastLDMI.HI.Climb

/-!
# The successful branch of a contact test

The two sets of block identifiers returned by the climb are disjoint.
If the two exit blocks differ, both exits are roots. The masks already
stored at the tested endpoints then give an actual shortest solution.
-/
namespace FastLDMI.HI
open LDMI Finset
open scoped symmDiff

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B : Board T I R K} {d : ℕ}
    {a b c e g x y u v : V T I R} {P Q H Z : Finset (V T I R)}
    {k : Finset R} {t : T}

structure Encounter (B : Board T I R K) (d : ℕ) (u v : V T I R) : Prop where
  lhs : u ∈ B.active
  rhs : v ∈ B.active
  edge : Edge B.matrix u v
  away : B.owner u ≠ B.owner v
  length : B.level u + B.level v = d
  first : ∀ i j, B.owner i ≠ B.owner j → Edge B.matrix i j →
    B.rank i ≤ B.rank u → B.rank j ≤ B.rank v → i = u ∧ j = v

omit [Fintype T] [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem Encounter.flip (h : Encounter B d u v) (alt : Alt B.matrix) : Encounter B d v u :=
  ⟨h.rhs,h.lhs,alt.flip h.edge,h.away.symm,(add_comm ..).trans h.length,
    fun _ _ ne e l r => (h.first _ _ ne.symm (alt.flip e) r l).symm⟩

theorem Encounter.apart (h : Encounter B d u v) (sep : Disjoint P Q) :
    FirstEdge B.matrix B.rank (B.span P) (B.span Q) u v := by
  refine ⟨h.edge,?_⟩
  intro i hi j hj
  apply h.first
  intro eq
  exact disjoint_left.mp sep ((B.mem_span.mp hi).2) (eq.symm ▸ (B.mem_span.mp hj).2)

namespace Forest
variable (h : Forest B d)
include h

theorem no_root (t : T) : root t ∉ B.heads :=
  fun m => B.label_ne (h.live (h.roots t).1) m rfl

theorem quiet_root (t : T) : Closed B.matrix B.used {root t} := by
  intro j used _ i hi
  rw [mem_singleton.mp hi]
  by_contra e
  obtain ⟨a,b⟩ := h.tips j used
  have bad := h.quiet _ a b _ e
  obtain ⟨_,eq⟩ := B.mem_block.mp bad
  rw [h.terminal] at eq
  have good : tip j ∈ B.block (root t) := B.mem_block.mpr ⟨h.marked a,eq.symm⟩
  rw [h.single] at good
  simp [tip,root] at good

theorem span_pairs (hp : P ⊆ B.heads) : B.span P ⊆ slots ∅ B.seen B.used := by
  intro i hi
  obtain ⟨known,m⟩ := B.mem_span.mp hi
  rcases i with v|((v|v)|(v|v))
  · exact False.elim (h.no_root v (h.terminal v ▸ hp m))
  all_goals simpa [Board.known,slots] using known

theorem walk (b : Branch B (root t) u P) :
    ∃ j, Walk B.matrix B.used B.rank B.level t u (B.mask u) j ∧
      slots {t} (B.mask u) j ⊆ B.span (insert (root t) P) := by
  obtain ⟨_,l,m⟩ := h.roots t
  have silent := h.quiet_root t
  by_cases nonempty : P.Nonempty
  · obtain ⟨f,hf,c⟩ := b.first nonempty
    obtain ⟨S,s,w⟩ := b.route h (h.pass b.heads) hf
    simp only [id_eq,c] at w
    have sub : slots (∅ : Finset T) B.seen B.used ⊆ slots {t} B.seen B.used :=
      slots_mono (empty_subset _) Subset.rfl Subset.rfl
    obtain ⟨j,p,q⟩ := w.root_walk rfl (s.trans ((h.span_pairs b.heads).trans sub)) l m silent
    refine ⟨j,p,?_⟩
    rw [q,Board.span_insert,h.single,singleton_union]
    exact insert_subset_insert _ s
  obtain ⟨rfl,rfl⟩ := b.cases'.resolve_right (fun m => nonempty ⟨_,m.1⟩)
  have eq : slots {t} (B.mask (root t)) (∅ : Finset R) = {root t} := by
    rw [m]
    ext i
    rcases i with _|((_|_)|(_|_)) <;> simp [root,slots]
  refine ⟨∅,⟨empty_subset _,by rw [eq]; exact Suffix.root ..,by rwa [eq],by rw [m,l,card_empty]⟩,?_⟩
  rw [eq,Board.span_insert,h.single,Board.span_empty,union_empty]

end Forest

theorem Fork.root_disjoint (h : Fork B u v c g P Q) (forest : Forest B d)
    (ne : B.owner c ≠ B.owner g) :
    Disjoint (insert c P) (insert g Q) := by
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := h.stop.resolve_left ne
  have diff : root (I := I) (R := R) i ≠ root j := fun e => ne (congrArg B.owner e)
  have a : root i ∉ Q := fun m => forest.no_root i (h.right.heads m)
  have b : root j ∉ P := fun m => forest.no_root j (h.left.heads m)
  exact disjoint_insert_left.mpr
    ⟨by simp [diff,a],disjoint_insert_right.mpr ⟨b,h.split⟩⟩

theorem Encounter.shortest [Fintype I] [Fintype R] {A : Mat (Axes T I) K}
    {time : R → ℕ} (h : Encounter B d u v) (forest : Forest B d)
    (fork : Fork B u v c g P Q) (ne : B.owner c ≠ B.owner g)
    (same : Same A B.matrix B.used) (bank : Reserve B.matrix B.used time)
    (prior : (plain A univ).distanceAtLeast d) :
    ∃ i j, c = root i ∧ g = root j ∧
      (plain A univ).Shortest d 1 {i,j} (B.mask u ∆ B.mask v) := by
  have sep := fork.root_disjoint forest ne
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := fork.stop.resolve_left ne
  obtain ⟨l,a,p⟩ := forest.walk fork.left
  obtain ⟨r,b,q⟩ := forest.walk fork.right
  exact ⟨i,j,rfl,rfl,Walk.shortest same bank forest.ranks a b ((B.apart sep).mono p q)
    ((h.apart sep).mono p q) h.length (mem_univ _) (mem_univ _) prior⟩

end FastLDMI.HI
