import FastLDMI.HI.Crown
import FastLDMI.HI.Keep

/-!
# Contraction with two distinct exits

The old common block supplies the base routes and retains its bud.
The entire matrix remains unchanged.
-/
namespace FastLDMI.HI
open LDMI Finset
variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d : ℕ}
    {a b c e f g i j u v x y z : V T I R} {H X Y P Q D L M : Finset (V T I R)}

namespace Joint
variable (h : Joint B d u v c g P Q) (ne : c ≠ g)
include h ne

omit [Fintype I] [Fintype R] in
theorem inside_flat (m : i ∈ B.block (B.owner c) ∪ B.span (P ∪ Q))
    (diff : i ≠ B.owner c) : i ∈ B.assigned ∨ i ∈ P ∪ Q := by
  rcases mem_union.mp m with k|k
  · exact .inl ((h.forest.outer _ (h.inherited ne).1).contents _ k diff)
  exact (h.forest.label_cases h.heads k).symm

theorem flat_claim :
    Claim B (B.coalesce d u v c (P ∪ Q)) (B.block (B.owner c) ∪ B.span (P ∪ Q))
      (B.owner c) (B.parent (B.owner c)) := by
  have lab := (h.inherited ne).1
  have old := h.forest.outer _ lab
  refine Claim.create ?_ ((B.closed_single _).union (B.closed_span _)) ?_
    (mem_union_left _ old.link.entrance) (B.mem_head.mp lab).2 ?_ (Forest.fresh_heads h.heads).symm
  · have sub : B.block (B.owner c) ∪ B.span (P ∪ Q) ⊆ B.known :=
      union_subset (filter_subset ..) (filter_subset ..)
    exact (union_eq_left.mpr sub).symm
  · intro t
    obtain ⟨r,s,k,_,_,eq⟩ := h.old_room ne
    rw [eq]; simp
  intro i hi
  exact mem_erase.mpr ⟨fun eq => h.free (eq ▸ hi),
    mem_union_right _ (h.forest.named_in h.heads hi)⟩

theorem flat_assigned :
    (B.coalesce d u v c (P ∪ Q)).assigned = B.assigned ∪ (P ∪ Q) := by
  have claim := h.flat_claim ne
  rw [claim.mark]
  ext i
  simp only [mem_union,mem_erase]
  have a := h.forest.named_in h.heads
  have b := h.free
  have k := h.inside_flat (i := i) ne
  grind

variable (small : ∀ x, B.rank x < Fintype.card (V T I R))
include small

theorem flat_layout :
    Layout B (B.coalesce d u v c (P ∪ Q)) d (P ∪ Q) ∅ c c B.parent := by
  have fresh := Forest.fresh_heads h.heads
  refine ⟨h.forest,small,by rw [h.flat_assigned ne,union_empty],fresh,
    disjoint_empty_right _,disjoint_empty_right _,
    fun _ hi => if_neg (disjoint_left.mp fresh hi),
    fun _ hi => if_neg (disjoint_left.mp fresh hi),?_,?_,by simp,rfl⟩
  · intro i hi
    change B.announce d (P ∪ Q) i ≤ d
    rw [Board.announce,if_pos hi]
    exact Nat.sub_le .. 
  intro i hi
  change d ≤ 2 * B.announce d (P ∪ Q) i
  rw [Board.announce,if_pos hi]
  exact (h.forest.upper h.heads hi).2

theorem flat_publication :
    Publication B (B.coalesce d u v c (P ∪ Q)) d u v (P ∪ Q) ∅ c c := by
  refine ⟨h.flat_layout ne small,mutation_refl h.forest.alt rfl,h.hit,h.heads,
    fun _ m => h.first_later m,?_,fun _ m => if_pos m⟩
  intro i hi
  change B.announce d (P ∪ Q) i + B.level (B.parent i) = d
  rw [Board.announce,if_pos hi,Nat.sub_add_cancel (h.forest.upper h.heads hi).1.le]

theorem flat_install :
    Install B (B.coalesce d u v c (P ∪ Q)) (B.block (B.owner c) ∪ B.span (P ∪ Q))
      (B.owner c) (B.parent (B.owner c)) d := by
  have l := h.flat_layout ne small
  exact ⟨l.unaltered rfl,h.flat_claim ne,fun _ he _ => l.entry rfl he,
    fun _ hj nj => (nj hj).elim⟩

theorem flat_redirect : Redirect B (B.coalesce d u v c (P ∪ Q)) (P ∪ Q) ∅
    (B.block (B.owner c) ∪ B.span (P ∪ Q)) (B.parent (B.owner c)) (B.owner c) c id := by
  have l := h.flat_layout ne small
  have o := h.forest.outer _ (h.inherited ne).1
  have lab := h.forest.live o.parent
  refine ⟨l.preserve rfl (h.old_gate ne) lab o.early,?_,?_,?_,?_,by simp⟩
  · rw [(h.flat_claim ne).mark]
    exact subset_union_right
  · intro x hx
    have q := h.forest.outer _ (h.heads hx)
    have j := h.forest.live q.parent
    exact ⟨h.parent_in hx,l.assignedOld j,l.older lab j (h.under ne hx),le_rfl,q.link.edge,
      l.oldlevel _ j,l.oldmask _ j⟩
  · intro i hi j hj lt
    exact l.older (h.forest.live (h.forest.outer _ (h.heads hi)).parent)
      (h.forest.live (h.forest.outer _ (h.heads hj)).parent) lt
  intro x hx _ i hi diff eq
  exact False.elim (ne (h.unique_parent hi hx diff eq).2)

theorem flat_above (m : i ∈ B.block (B.owner c) ∪ B.span (P ∪ Q)) (diff : i ≠ B.owner c) :
    (B.coalesce d u v c (P ∪ Q)).rank (B.parent (B.owner c)) <
      (B.coalesce d u v c (P ∪ Q)).rank i := by
  have l := h.flat_layout ne small
  have adv := l.unaltered rfl
  have head := (h.inherited ne).1
  have old := h.forest.outer _ head
  rcases mem_union.mp m with a|a
  · exact adv.late head a diff
  rcases h.forest.label_cases h.heads a with b|b
  · exact adv.after (h.forest.live old.parent) old.early (fun _ => l.high _ b)
  have lt := (h.under ne (B.mem_span.mp a).2).trans
    ((h.forest.outer _ (h.heads (B.mem_span.mp a).2)).above _
      (B.mem_block.mpr ⟨h.forest.marked b,rfl⟩) (B.label_ne b (h.heads (B.mem_span.mp a).2)))
  exact l.older (h.forest.live old.parent) b lt

theorem coalesce : Forest (B.coalesce d u v c (P ∪ Q)) d := by
  have inst := h.flat_install ne small
  have pub := h.flat_publication ne small
  have red := h.flat_redirect ne small
  have l := pub.layout
  have head := (h.inherited ne).1
  have o := h.forest.outer _ head
  apply inst.forest
  refine ⟨.inr (h.old_room ne),fun _ m => h.flat_above ne small m,red.gate,
    o.parent,o.early,?_,?_,?_⟩
  · intro i hi act
    exact pub.routes red (disjoint_empty_right _) h.fork.split h.disjoint rfl
      (fun _ m => l.base rfl head m) (l.wing rfl head rfl h.fork.left)
      (l.wing rfl head h.common.symm h.fork.right)
      (fun _ m no => (mem_union.mp m).resolve_left no) hi act
  · intro i hi di was no
    exact False.elim (no (mem_union_right _ ((h.inside_flat ne hi di).resolve_left was)))
  intro i hi di was _
  exact pub.high red ((h.inside_flat ne hi di).resolve_left was)

end Joint
end FastLDMI.HI
