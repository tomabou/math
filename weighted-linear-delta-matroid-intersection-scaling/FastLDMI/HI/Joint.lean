import FastLDMI.HI.Encounter
import FastLDMI.HI.Wing

/-!
# Geometry of a successful common-ancestor query

Each nonempty branch is reached by exactly one contact from its exit.
Only the two first entrances can share a parent. If the exits coincide
both branches are nonempty. Otherwise their common block is already a
blossom, and its old bud is retained.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B : Board T I R K} {d : ℕ}
    {a c e f g x y u v : V T I R} {P Q H : Finset (V T I R)}

namespace Branch
variable (b : Branch B c u P) (h : Forest B d)
include b h

theorem parent_mem (m : e ∈ P) : B.parent e = c ∨ B.parent e ∈ B.span P := by
  induction b with
  | nil => simp at m
  | @push u P s hu he ih =>
    rw [Board.span_insert]
    rcases mem_insert.mp m with rfl|k
    · rcases s.cases' with ⟨_,rfl⟩|z
      · exact .inl rfl
      exact .inr (mem_union_right _ (B.into z.1 (h.home s.finish)))
    exact (ih k).imp_right (mem_union_right _)

theorem barrier (m : e ∈ P) (p : B.parent e = c) :
    Gate B.matrix B.rank c e (B.span P) := by
  have arrow := (h.outer _ (b.heads m)).link
  rw [p] at arrow
  refine ⟨B.into m arrow.entrance,arrow.edge,?_,?_⟩
  · intro i hi j hit
    obtain ⟨l,k⟩ := B.mem_span.mp hi
    exact ((b.lengths h).2 _ k).1.trans ((h.outer _ (b.heads k)).link.limit _
      (B.mem_block.mpr ⟨l,rfl⟩) _ hit)
  intro i hi j hit le
  obtain ⟨l,k⟩ := B.mem_span.mp hi
  have sub := (h.outer _ (b.heads k)).link
  have lo := ((b.lengths h).2 _ k).1
  obtain ⟨rfl,eq⟩ := sub.exactHit _ (B.mem_block.mpr ⟨l,rfl⟩) _ hit (le.trans lo)
  have z := h.ranks (le_antisymm le lo)
  exact ⟨z,eq.trans (b.origin_unique h k m (z.trans p.symm))⟩

end Branch

structure Joint (B : Board T I R K) (d : ℕ) (u v c g : V T I R)
    (P Q : Finset (V T I R)) : Prop where
  forest : Forest B d
  hit : Encounter B d u v
  fork : Fork B u v c g P Q
  common : B.owner c = B.owner g

namespace Joint
variable (h : Joint B d u v c g P Q)
include h

theorem flip : Joint B d v u g c Q P :=
  ⟨h.forest,h.hit.flip h.forest.alt,h.fork.flip,h.common.symm⟩

theorem heads : P ∪ Q ⊆ B.heads := union_subset h.fork.left.heads h.fork.right.heads

theorem occupied : (P ∪ Q).Nonempty := h.fork.different h.common h.hit.away

theorem free : B.owner c ∉ P ∪ Q := by
  intro mem
  rcases mem_union.mp mem with m|m
  · exact h.fork.left.free h.forest m
  exact h.fork.right.free h.forest (h.common ▸ m)

theorem disjoint : Disjoint (B.block (B.owner c)) (B.span (P ∪ Q)) := B.separate h.free

theorem first_later (m : e ∈ P ∪ Q) : B.height e < B.rank u ∧ B.height e < B.rank v := by
  rcases mem_union.mp m with l|r
  · exact ⟨((h.fork.left.lengths h.forest).2 _ l).2,
      h.fork.left.touched h.forest (h.forest.alt.flip h.hit.edge) l⟩
  exact ⟨h.fork.right.touched h.forest h.hit.edge r,((h.fork.right.lengths h.forest).2 _ r).2⟩

theorem nonempty (eq : c = g) : P.Nonempty := by
  by_contra no
  obtain ⟨_,ec⟩ := h.fork.left.cases'.resolve_right (fun m => no ⟨_,m.1⟩)
  obtain ⟨i,m⟩ := h.occupied
  have r := (mem_union.mp m).resolve_left (fun k => no ⟨_,k⟩)
  have prior := ((h.fork.right.lengths h.forest).2 _ r).1
  rw [← eq,ec] at prior
  exact (h.first_later m).1.not_ge prior

theorem two (eq : c = g) : 2 ≤ (P ∪ Q).card := by
  rw [card_union_of_disjoint h.fork.split]
  have := card_pos.mpr (h.nonempty eq)
  have := card_pos.mpr (h.flip.nonempty eq.symm)
  omega

theorem inherited (ne : c ≠ g) : B.owner c ∈ B.heads ∧ Grown (B.owner c) (B.block (B.owner c)) := by
  have lc := h.forest.home h.fork.left.start
  have rg := h.forest.home h.fork.right.start
  rw [← h.common] at rg
  have nonroot : ¬ AtRoot c := by
    rintro ⟨t,rfl⟩
    rw [h.forest.terminal,h.forest.single] at rg
    exact ne (mem_singleton.mp rg).symm
  have he := h.forest.branch h.fork.left.start nonroot
  exact ⟨he,(h.forest.outer _ he).blossom lc rg ne
    (B.label_ne (h.forest.live h.fork.left.start) he)
    (B.label_ne (h.forest.live h.fork.right.start) he)⟩

theorem common_parent (l : e ∈ P) (r : f ∈ Q) (eq : B.parent e = B.parent f) :
    B.parent e = c ∧ c = g := by
  have p := h.fork.left.parent_mem h.forest l
  have q := h.fork.right.parent_mem h.forest r
  rw [← eq] at q
  rcases p with a|a <;> rcases q with b|b
  · exact ⟨a,a.symm.trans b⟩
  · rw [a] at b
    exact False.elim (h.free (mem_union_right _ (B.mem_span.mp b).2))
  · rw [b] at a
    exact False.elim (h.flip.free (mem_union_right _ (B.mem_span.mp a).2))
  exact False.elim (disjoint_left.mp (B.apart h.fork.split) a b)

theorem unique_parent (l : e ∈ P ∪ Q) (r : f ∈ P ∪ Q) (ne : e ≠ f)
    (eq : B.parent e = B.parent f) : B.parent e = c ∧ c = g := by
  rcases mem_union.mp l with l|l <;> rcases mem_union.mp r with r|r
  · exact False.elim (ne (h.fork.left.origin_unique h.forest l r eq))
  · exact h.common_parent l r eq
  · obtain ⟨a,b⟩ := h.common_parent r l eq.symm
    exact ⟨eq.trans a,b⟩
  exact False.elim (ne (h.fork.right.origin_unique h.forest l r eq))

end Joint
end FastLDMI.HI
