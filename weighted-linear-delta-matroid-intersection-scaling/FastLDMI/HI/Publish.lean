import FastLDMI.HI.Visit

/-!
# Publishing the entrances of a contraction

Their levels bring the old parent sums to the current round. Both
tested endpoints precede all new labels, including on a central scan.
Consequently no new label can invalidate the first-edge certificate.
-/
namespace FastLDMI.HI
open LDMI Finset
open scoped symmDiff

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d : ℕ}
    {a b c e f g i j r u v x y : V T I R} {H X Y P Q : Finset (V T I R)}

def Board.announce (B : Board T I R K) (d : ℕ) (X : Finset (V T I R)) (x : V T I R) :=
  if x ∈ X then d - B.level (B.parent x) else B.level x

def Board.combine (B : Board T I R K) (u v : V T I R) (X : Finset (V T I R))
    (x : V T I R) :=
  if x ∈ X then B.mask u ∆ B.mask v ∆ B.mask (B.parent x) else B.mask x

def Board.coalesce (B : Board T I R K) (d : ℕ) (u v c : V T I R)
    (X : Finset (V T I R)) : Board T I R K :=
  let e := B.owner c
  B.issue d B.matrix (B.announce d X) (B.combine u v X) B.seen B.used
    (B.block e ∪ B.span X) X X ∅ e (B.parent e) c c B.parent

def Board.attach (B : Board T I R K) (d : ℕ) (u v c f : V T I R) (X : Finset (V T I R))
    (j : R) : Board T I R K :=
  let H := B.span X
  let S := insert (bud j) (insert (tip j) H)
  let A := insertPair B.matrix H (bud j) (tip j) c f
  let l := fun i => if i = tip j then B.level c else B.announce d X i
  let m := fun i => if i = tip j then B.mask c else B.combine u v X i
  B.issue d A l m B.seen (insert j B.used) S (X.erase f) X {tip j}
    (bud j) c c f B.parent

structure Publication (B C : Board T I R K) (d : ℕ) (u v : V T I R)
    (X Y : Finset (V T I R)) (c f : V T I R) : Prop where
  layout : Layout B C d X Y c f B.parent
  matrix : Mutation B C X Y
  contact : Encounter B d u v
  heads : X ⊆ B.heads
  early : ∀ x ∈ X, B.height x < B.rank u ∧ B.height x < B.rank v
  levels : ∀ x ∈ X, C.level x + B.level (B.parent x) = d
  marks : ∀ x ∈ X, C.mask x = B.mask u ∆ B.mask v ∆ B.mask (B.parent x)

namespace Publication
variable (h : Publication B C d u v X Y c f)
include h

theorem swap : Publication B C d v u X Y c f :=
  ⟨h.layout,h.matrix,h.contact.flip h.layout.old.alt,h.heads,
    fun _ m => (h.early _ m).symm,h.levels,fun _ m => by
      rw [h.marks _ m,symmDiff_comm (B.mask u)]⟩

theorem past (hx : x ∈ X) : C.rank u < C.rank x := by
  have l := h.layout
  have a := l.old.live h.contact.lhs
  have b := l.old.live h.contact.rhs
  have y := l.old.live (l.old.outer _ (h.heads hx)).parent
  have k := l.old.order _ y _ b (h.early _ hx).2.le
  apply l.appended a hx
  rw [l.oldlevel _ a]
  have := h.contact.length
  have := h.levels _ hx
  omega

theorem earlier (no : i ∉ Y) (le : C.rank i ≤ C.rank u) :
    i ∈ B.assigned ∧ B.rank i ≤ B.rank u := by
  have a := h.layout.old.live h.contact.lhs
  have lab : i ∈ C.assigned := by
    by_contra n
    exact (h.layout.later (h.layout.assignedOld a) n).not_ge le
  rw [h.layout.assigned] at lab
  have b := (mem_union.mp ((mem_union.mp lab).resolve_right no)).resolve_right
    (fun hit => (h.past hit).not_ge le)
  exact ⟨b,(h.layout.ranked b a).mp le⟩

theorem first (off : Disjoint P Y)
    (sep : ∀ i ∈ P, ∀ j ∈ Q, i ∈ B.assigned → j ∈ B.assigned → B.owner i ≠ B.owner j) :
    FirstEdge C.matrix C.rank P Q u v := by
  have old := h.layout.old
  have a := old.live h.contact.lhs
  have b := old.live h.contact.rhs
  have prev := h.layout.advance h.matrix
  refine ⟨by rw [Edge,← prev.unchanged _ a _ b]; exact h.contact.edge,?_⟩
  intro i hi j hj edge le₁ le₂
  obtain ⟨m,s⟩ := h.earlier (disjoint_left.mp off hi) le₁
  have no : j ∉ Y := by
    intro bad
    exact prev.alt.flip edge (h.matrix.silence _ bad _ (old.marked m)
      (disjoint_left.mp h.layout.oldX m))
  obtain ⟨n,t⟩ := h.swap.earlier no le₂
  rw [Edge,← prev.unchanged _ m _ n] at edge
  exact h.contact.first _ _ (sep _ hi _ hj m n) edge s t

theorem older (hx : x ∈ X) (hi : i ∈ B.assigned) (late : C.rank x < C.rank i) :
    ∃ j ∈ B.assigned, Edge C.matrix j i ∧ C.rank j < C.rank (B.parent x) := by
  have l := h.layout
  have later : C.level x < B.level i := by
    by_contra! ne
    exact late.not_ge (l.appended hi hx ((l.oldlevel _ hi).le.trans ne)).le
  have y := l.old.outer _ (h.heads hx)
  have j := y.early
  have k := h.levels _ hx
  obtain ⟨z,_,lab,edge,limit⟩ := l.old.high _ hi (by omega)
  have p := l.old.live y.parent
  have rank : B.rank z < B.rank (B.parent x) := by
    by_contra! le
    have := l.old.order _ p _ lab le
    omega
  exact ⟨z,lab,by rw [Edge,← (l.advance h.matrix).unchanged _ lab _ hi]; exact edge,
    l.older lab p rank⟩

end Publication
end FastLDMI.HI
