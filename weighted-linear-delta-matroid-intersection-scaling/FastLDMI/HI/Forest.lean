import FastLDMI.HI.Trace
import FastLDMI.HI.Round

/-!
# The current partition and its local certificates

A block identifier is the singleton itself at a root and the entrance
elsewhere. Only the parent of each current entrance will be queried.
The other labels of a block already have local routes, so historical
parent pointers are unnecessary.
-/
namespace FastLDMI.HI
open LDMI Finset

structure Board (T I R K : Type) extends Frame T I R K where
  used : Finset R
  seen : Finset I
  assigned : Finset (V T I R)
  active : Finset (V T I R)
  owner : V T I R → V T I R
  parent : V T I R → V T I R

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T]
    {B : Board T I R K} {d : ℕ}
    {a b c e g x y u v : V T I R} {P Q H : Finset (V T I R)}
    {w s : Finset I} {k j : Finset R}

namespace Board
variable (B : Board T I R K)

def known : Finset (V T I R) := slots univ B.seen B.used
def heads : Finset (V T I R) := B.known \ B.assigned
def block (e : V T I R) := B.known.filter (B.owner · = e)
def span (P : Finset (V T I R)) := B.known.filter (B.owner · ∈ P)
def before (u v : V T I R) := B.rank u < B.rank v
def height (e : V T I R) := B.rank (B.parent e)

@[simp] theorem mem_head : e ∈ B.heads ↔ e ∈ B.known ∧ e ∉ B.assigned := mem_sdiff
@[simp] theorem mem_block : x ∈ B.block e ↔ x ∈ B.known ∧ B.owner x = e :=
  mem_filter
@[simp] theorem mem_span : x ∈ B.span P ↔ x ∈ B.known ∧ B.owner x ∈ P :=
  mem_filter

theorem into {e : V T I R} (he : e ∈ P) : B.block e ⊆ B.span P :=
  fun _ h => mem_span _ |>.mpr
    ⟨(mem_block _ |>.mp h).1,(mem_block _ |>.mp h).2.symm ▸ he⟩

@[simp] theorem span_empty : B.span ∅ = ∅ := by ext; simp
@[simp] theorem span_insert : B.span (insert e P) = B.block e ∪ B.span P := by
  ext; simp; grind
@[simp] theorem span_union : B.span (P ∪ Q) = B.span P ∪ B.span Q := by
  ext; simp; grind

theorem separate (h : e ∉ P) : Disjoint (B.block e) (B.span P) := by
  simp only [disjoint_left,mem_block,mem_span]; grind

theorem apart (h : Disjoint P Q) : Disjoint (B.span P) (B.span Q) := by
  simp only [disjoint_left,mem_span] at *; grind

theorem label_ne (hi : x ∈ B.assigned) (he : e ∈ B.heads) : x ≠ e :=
  fun eq => ((B.mem_head).mp he).2 (eq ▸ hi)

end Board

/-- A root is never included in a contraction. -/
def AtRoot (x : V T I R) : Prop := ∃ t, x = root t

/-- Unmerged real pairs have one label, their lower endpoint. -/
def Bare (e : V T I R) (C : Finset (V T I R)) :=
  ∃ i : I, C = {fst i,snd i} ∧ (e = fst i ∨ e = snd i)

/-- An entrance created by a contraction is a bud. Its entire block is
a union of pairs and no terminal is in the block. -/
def Grown (e : V T I R) (C : Finset (V T I R)) :=
  ∃ (r : R) (s : Finset I) (k : Finset R), e = bud r ∧ r ∈ k ∧ C = slots ∅ s k

variable [Field K]

structure Outer (B : Board T I R K) (d : ℕ) (e : V T I R) : Prop where
  shape : Bare e (B.block e) ∨ Grown e (B.block e)
  contents : ∀ i ∈ B.block e, i ≠ e → i ∈ B.assigned
  above : ∀ i ∈ B.block e, i ≠ e → B.rank (B.parent e) < B.rank i
  link : Gate B.matrix B.rank (B.parent e) e (B.block e)
  parent : B.parent e ∈ B.active
  early : 2 * B.level (B.parent e) < d
  routes : ∀ u ∈ B.block e, u ∈ B.active →
    ∃ P ⊆ B.block e, Trace B.toFrame d B.used (B.parent e) e u P

structure Forest (B : Board T I R K) (d : ℕ) : Prop where
  alt : Alt B.matrix
  ranks : Function.Injective B.rank
  order : ∀ i ∈ B.assigned, ∀ j ∈ B.assigned,
    B.rank i ≤ B.rank j → B.level i ≤ B.level j
  later : ∀ i ∈ B.assigned, ∀ j ∉ B.assigned, B.rank i < B.rank j
  live : B.active ⊆ B.assigned
  marked : B.assigned ⊆ B.known
  single : ∀ t, B.block (root t) = {root t}
  roots : ∀ t, root t ∈ B.active ∧ B.level (root t) = 0 ∧ B.mask (root t) = ∅
  named : ∀ i ∈ B.known, AtRoot i ∨ B.owner i ∈ B.heads
  outer : ∀ e ∈ B.heads, Outer B d e
  quiet : ∀ i ∈ B.assigned, i ∉ B.active →
    ∀ j, Edge B.matrix i j → j ∈ B.block (B.owner i)
  tips : ∀ j ∈ B.used, tip j ∈ B.assigned ∧ tip j ∉ B.active
  high : ∀ i ∈ B.assigned, d+1 < 2 * B.level i →
    ∃ j ∈ B.block (B.owner i), j ∈ B.assigned ∧
      Edge B.matrix j i ∧ B.level i + B.level j ≤ d

namespace Outer
variable (h : Outer B d e)
include h

theorem fixed : B.owner e = e := ((B.mem_block).mp h.link.entrance).2

theorem paired : ∃ (s : Finset I) (k : Finset R),
    B.block e = slots ∅ s k := by
  rcases h.shape with ⟨i,hi,_⟩|⟨r,s,k,_,_,p⟩
  · refine ⟨{i},∅,?_⟩
    rw [hi]
    ext z
    rcases z with _|((_|_)|(_|_)) <;> simp [fst,snd,slots]
  exact ⟨s,k,p⟩

theorem blossom (xmem : x ∈ B.block e) (ymem : y ∈ B.block e) (ne : x ≠ y)
    (ex : x ≠ e) (ey : y ≠ e) : Grown e (B.block e) := by
  rcases h.shape with ⟨i,hi,n⟩|a
  · rw [hi] at xmem ymem
    simp only [mem_insert,mem_singleton] at *
    grind
  exact a

end Outer

namespace Forest
variable (h : Forest B d)
include h

theorem home (hi : x ∈ B.active) : x ∈ B.block (B.owner x) :=
  (B.mem_block).mpr ⟨h.marked (h.live hi),rfl⟩

theorem terminal (t : T) : B.owner (root t) = root t := by
  have mem : root t ∈ B.block (root t) := by rw [h.single]; exact mem_singleton_self _
  exact ((B.mem_block).mp mem).2

theorem branch (hi : x ∈ B.active) (hx : ¬ AtRoot x) : B.owner x ∈ B.heads :=
  (h.named _ (h.marked (h.live hi))).resolve_left hx

theorem smaller (hi : x ∈ B.active) (hx : B.owner x ∈ B.heads) :
    B.height (B.owner x) < B.rank x :=
  (h.outer _ hx).above _ (h.home hi) (B.label_ne (h.live hi) hx)

theorem child (he : e ∈ B.heads) : B.owner (B.parent e) ≠ e := by
  intro same
  have sub := h.home (h.outer _ he).parent
  rw [same] at sub
  exact lt_irrefl _ ((h.outer _ he).above _ sub (B.label_ne (h.live (h.outer _ he).parent) he))

theorem child_height (he : e ∈ B.heads) (hp : B.owner (B.parent e) ∈ B.heads) :
    B.height (B.owner (B.parent e)) < B.height e :=
  h.smaller (h.outer _ he).parent hp

theorem below (hi : x ∈ B.active) (hx : B.owner x ∈ B.heads) (edge : Edge B.matrix y x) :
    B.height (B.owner x) < B.rank y := by
  by_contra! le
  exact B.label_ne (h.live hi) hx
    ((h.outer _ hx).link.exactHit _ (h.home hi) _ edge le).2

theorem inactive (i : V T I R) (hi : i ∈ B.assigned) (j : V T I R)
    (e : Edge B.matrix i j) (other : B.owner i ≠ B.owner j) : i ∈ B.active := by
  by_contra no
  exact other ((B.mem_block.mp (h.quiet i hi no j e)).2.symm)

end Forest
end FastLDMI.HI
