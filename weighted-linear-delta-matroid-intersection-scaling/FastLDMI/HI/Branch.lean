import FastLDMI.HI.Forest

/-!
# Branches of the current forest

The traversal stores the set of block identifiers below the common
ancestor on each side of a contact. Along a nonempty branch the rank of
the entrance parent rises strictly. This proves both termination of the
climb and disjointness of its two output sets.
-/
namespace FastLDMI.HI
open Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] {B : Board T I R K} {d : ℕ}
    {a b c e g x y u v : V T I R} {P Q H : Finset (V T I R)}

inductive Branch (B : Board T I R K) :
    V T I R → V T I R → Finset (V T I R) → Prop where
  | nil {c} (act : c ∈ B.active) : Branch B c c ∅
  | push {c u P} (s : Branch B c (B.parent (B.owner u)) P)
      (act : u ∈ B.active) (head : B.owner u ∈ B.heads) :
      Branch B c u (insert (B.owner u) P)

namespace Branch
variable (p : Branch B c u P)
include p

theorem start : c ∈ B.active := by
  induction p with
  | nil h => exact h
  | push _ _ _ ih => exact ih

theorem finish : u ∈ B.active := by
  cases p with
  | nil h | push _ h _ => exact h

theorem heads : P ⊆ B.heads := by
  induction p with
  | nil => exact empty_subset _
  | push _ _ h ih => exact insert_subset h ih

theorem cases' : (P = ∅ ∧ c = u) ∨ (B.owner u ∈ P ∧ B.owner u ∈ B.heads) := by
  cases p with
  | nil => exact .inl ⟨rfl,rfl⟩
  | push _ _ h => exact .inr ⟨mem_insert_self ..,h⟩

theorem first (m : P.Nonempty) : ∃ f ∈ P, B.parent f = c := by
  induction p with
  | nil => simp at m
  | @push u P s _ _ ih =>
    by_cases hp : P.Nonempty
    · obtain ⟨f,hf,eq⟩ := ih hp
      exact ⟨f,mem_insert_of_mem hf,eq⟩
    obtain ⟨rfl,eq⟩ := s.cases'.resolve_right (fun h => hp ⟨_,h.1⟩)
    exact ⟨_,mem_insert_self ..,eq.symm⟩

variable [Field K] (forest : Forest B d)
include forest

theorem lengths : B.rank c ≤ B.rank u ∧
    ∀ e ∈ P, B.rank c ≤ B.height e ∧ B.height e < B.rank u := by
  induction p with
  | nil => exact ⟨le_rfl,by simp⟩
  | @push u P s hu he ih =>
    have k := forest.smaller hu he
    refine ⟨ih.1.trans k.le,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|m
    · exact ⟨ih.1,k⟩
    exact ⟨(ih.2 _ m).1,(ih.2 _ m).2.trans k⟩

theorem prior (he : e ∈ P) (ne : e ≠ B.owner u) : B.height e < B.height (B.owner u) := by
  cases p with
  | nil => simp at he
  | push s _ _ => exact ((s.lengths forest).2 _ ((mem_insert.mp he).resolve_left ne)).2

theorem free : B.owner c ∉ P := by
  intro m
  exact (forest.smaller p.start (p.heads m)).not_ge ((p.lengths forest).2 _ m).1

theorem origin_unique (he : e ∈ P) (hg : g ∈ P)
    (eq : B.parent e = B.parent g) : e = g := by
  induction p with
  | nil => simp at he
  | @push u P s hu h ih =>
    have lt := (s.lengths forest).2
    rcases mem_insert.mp he with rfl|le <;> rcases mem_insert.mp hg with rfl|lg
    · rfl
    · exact False.elim ((lt _ lg).2.ne (congrArg B.rank eq.symm))
    · exact False.elim ((lt _ le).2.ne (congrArg B.rank eq))
    exact ih le lg

theorem touched (hit : LDMI.Edge B.matrix v u) (he : e ∈ P) :
    B.height e < B.rank v := by
  have m := p.cases'.resolve_left (fun h => by simp [h.1] at he)
  have k := forest.below p.finish m.2 hit
  by_cases l : e = B.owner u
  · rwa [l]
  exact (p.prior forest he l).trans k

end Branch

structure Fork (B : Board T I R K) (u v c g : V T I R)
    (P Q : Finset (V T I R)) : Prop where
  left : Branch B c u P
  right : Branch B g v Q
  split : Disjoint P Q
  stop : B.owner c = B.owner g ∨ (AtRoot c ∧ AtRoot g)

namespace Fork

theorem flip (h : Fork B u v c g P Q) : Fork B v u g c Q P :=
  ⟨h.right,h.left,h.split.symm,h.stop.imp Eq.symm And.symm⟩

variable [Field K] (forest : Forest B d)
include forest

theorem up (h : Fork B (B.parent (B.owner u)) v c g P Q) (hu : u ∈ B.active)
    (head : B.owner u ∈ B.heads) (away : B.owner u ≠ B.owner v)
    (take : B.owner v ∈ B.heads → B.height (B.owner v) ≤ B.height (B.owner u)) :
    Fork B u v c g (insert (B.owner u) P) Q := by
  refine ⟨.push h.left hu head,h.right,disjoint_insert_left.mpr ⟨?_,h.split⟩,h.stop⟩
  intro bad
  have hh := (h.right.cases'.resolve_left (fun e => by simp [e.1] at bad)).2
  exact (h.right.prior forest bad away).not_ge (take hh)

omit [Field K] forest in
theorem different (h : Fork B u v c g P Q) (eq : B.owner c = B.owner g) (ne : B.owner u ≠ B.owner v) : (P ∪ Q).Nonempty := by
  rcases h.left.cases' with ⟨rfl,rfl⟩|l
  · rcases h.right.cases' with ⟨rfl,rfl⟩|r
    · contradiction
    exact ⟨_,mem_union_right _ r.1⟩
  exact ⟨_,mem_union_left _ l.1⟩

end Fork
end FastLDMI.HI
