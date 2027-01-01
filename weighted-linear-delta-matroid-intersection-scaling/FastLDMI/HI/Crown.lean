import FastLDMI.HI.Assembly

/-!
# Geometry of unions of contracted blocks

The identifiers of a selected set of non-root blocks are exactly the
unlabelled positions of their union. Adding that union to the common
ancestor keeps its bud and its contact barrier.
-/
namespace FastLDMI.HI
open LDMI Finset
variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B C : Board T I R K} {d : ℕ}
    {a b c e f g i j u v x y z : V T I R} {H X Y P Q D L M : Finset (V T I R)}
    {τ : V T I R → V T I R}

namespace Forest
variable (fr : Forest B d) (sub : X ⊆ B.heads)
include fr sub

theorem paired : ∃ s k, B.span X = slots ∅ s k := by
  induction X using Finset.induction_on with
  | empty =>
    refine ⟨∅,∅,?_⟩
    rw [Board.span_empty]
    ext i
    rcases i with _|((_|_)|(_|_)) <;> simp [slots]
  | @insert i X _ ih =>
    obtain ⟨e,t⟩ := insert_subset_iff.mp sub
    obtain ⟨s,k,p⟩ := ih t
    obtain ⟨a,b,q⟩ := (fr.outer _ e).paired
    exact ⟨a ∪ s,b ∪ k,by rw [Board.span_insert,p,q,slots_union,union_empty]⟩

theorem named_in : X ⊆ B.span X := by
  intro i hi
  exact B.into hi (fr.outer _ (sub hi)).link.entrance

theorem label_cases (m : i ∈ B.span X) : i ∈ X ∨ i ∈ B.assigned := by
  obtain ⟨l,k⟩ := B.mem_span.mp m
  by_cases t : i = B.owner i
  · exact .inl (t.symm ▸ k)
  exact .inr ((fr.outer _ (sub k)).contents _ (B.mem_block.mpr ⟨l,rfl⟩) t)

theorem no_single (t : T) : root t ∉ B.span X := by
  intro m
  have x := (B.mem_span.mp m).2
  rw [fr.terminal] at x
  exact fr.no_root t (sub x)

omit fr [Field K] in
theorem fresh_heads : Disjoint B.assigned X :=
  disjoint_left.mpr fun _ hi hx => (B.mem_head.mp (sub hx)).2 hi

theorem upper (hx : x ∈ X) : B.level (B.parent x) < d ∧
    d ≤ 2 * (d - B.level (B.parent x)) := by
  have := (fr.outer _ (sub hx)).early
  omega

end Forest

namespace Joint
variable (h : Joint B d u v c g P Q)
include h

theorem parent_in (hx : x ∈ P ∪ Q) :
    B.parent x ∈ B.block (B.owner c) ∪ B.span (P ∪ Q) := by
  rw [Board.span_union]
  rcases mem_union.mp hx with m|m
  · rcases h.fork.left.parent_mem h.forest m with a|a
    · rw [a]; exact mem_union_left _ (h.forest.home h.fork.left.start)
    exact mem_union_right _ (mem_union_left _ a)
  rcases h.fork.right.parent_mem h.forest m with a|a
  · rw [a,h.common]; exact mem_union_left _ (h.forest.home h.fork.right.start)
  exact mem_union_right _ (mem_union_right _ a)

theorem other_parent (hx : x ∈ P ∪ Q) (eq : c = g) (ne : B.parent x ≠ c) :
    B.parent x ∈ B.span (P ∪ Q) := by
  rw [Board.span_union]
  rcases mem_union.mp hx with m|m
  · exact mem_union_left _ ((h.fork.left.parent_mem h.forest m).resolve_left ne)
  exact mem_union_right _ ((h.fork.right.parent_mem h.forest m).resolve_left
    (fun l => ne (l.trans eq.symm)))

theorem after (hx : x ∈ P ∪ Q) (eq : c = g) : B.rank c ≤ B.height x := by
  rcases mem_union.mp hx with m|m
  · exact ((h.fork.left.lengths h.forest).2 _ m).1
  rw [eq]
  exact ((h.fork.right.lengths h.forest).2 _ m).1

theorem old_room (ne : c ≠ g) :
    Grown (B.owner c) (B.block (B.owner c) ∪ B.span (P ∪ Q)) := by
  obtain ⟨r,s,k,e,w,p⟩ := (h.inherited ne).2
  obtain ⟨t,l,q⟩ := h.forest.paired h.heads
  exact ⟨r,s ∪ t,k ∪ l,e,mem_union_left _ w,
    by rw [p,q,slots_union,union_empty]⟩

theorem under (ne : c ≠ g) (hx : x ∈ P ∪ Q) :
    B.height (B.owner c) < B.height x := by
  rcases mem_union.mp hx with m|m
  · exact (h.forest.smaller h.fork.left.start (h.inherited ne).1).trans_le
      ((h.fork.left.lengths h.forest).2 _ m).1
  rw [h.common]
  exact (h.forest.smaller h.fork.right.start (h.flip.inherited ne.symm).1).trans_le
    ((h.fork.right.lengths h.forest).2 _ m).1

theorem old_gate (ne : c ≠ g) :
    Gate B.matrix B.rank (B.parent (B.owner c)) (B.owner c)
      (B.block (B.owner c) ∪ B.span (P ∪ Q)) := by
  have o := (h.forest.outer _ (h.inherited ne).1).link
  have strict : ∀ i ∈ B.span (P ∪ Q), ∀ j, Edge B.matrix j i →
      B.height (B.owner c) < B.rank j := by
    intro i hi j ed
    obtain ⟨m,k⟩ := B.mem_span.mp hi
    exact (h.under ne k).trans_le ((h.forest.outer _ (h.heads k)).link.limit _
      (B.mem_block.mpr ⟨m,rfl⟩) _ ed)
  refine ⟨mem_union_left _ o.entrance,o.edge,?_,?_⟩
  · intro i hi j hit
    exact (mem_union.mp hi).elim (fun m => o.limit _ m _ hit) (fun m => (strict _ m _ hit).le)
  intro i hi j hit le
  exact (mem_union.mp hi).elim (fun m => o.exactHit _ m _ hit le)
    (fun m => ((strict _ m _ hit).not_ge le).elim)

end Joint
end FastLDMI.HI
