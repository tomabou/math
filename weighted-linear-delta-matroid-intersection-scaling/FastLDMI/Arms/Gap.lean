import FastLDMI.Arms.Slice

/-! # Witness for a nontrivial terminal component

The right side of the fork has a nonzero direction from the initial row
or from one of the earlier pivot rows. We prove this by reordering that
one fork for the purpose of applying the reachability lemma.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f g : V → K}
    {X A : Site V K} {L P R : List (Site V K)}

def Gap (h : V → V) (B : Matrix V V K) (A : Site V K)
    (P : List (Site V K)) (X : Site V K) : Prop :=
  X.zone.card ≤ 2 ∨
  ∃ D M s t u f g, P = D ++ M ∧
    March h B A.zone D ((s ∪ t) ∪ u) ∧
    Clean h B s ∧ Clean h B t ∧ Cross B s t f g ∧
    (∀ Y ∈ M ++ [X], Y.zone ⊆ s ∧ ∀ r, ¬Y.off r → hit h B s f r) ∧
    (hit h B t g A.normal ∨ ∃ H ∈ D, hit h B t g (B H.pivot))

theorem gap_reach (d : Axis V) (k : Clean h B A.zone) (a : A.Active h B)
    (q : March h B A.zone P ((s ∪ t) ∪ u))
    (m : s.Nonempty) (c : Cross B s t f g) (n : Cross B (s ∪ t) u 0 0)
    (r : Clean h B t) (b : ∃ j ∈ t, g j ≠ 0) :
    hit h B t g A.normal ∨ ∃ H ∈ P, hit h B t g (B H.pivot) := by
  classical
  obtain ⟨_,_,_,_,_,_,w⟩ := ScanView.compute_part d r g
  obtain ⟨L,v,o⟩ := w.pour
  obtain ⟨i,z⟩ := w.touched b
  have p := (o.cover _).mpr ⟨i,z,rfl⟩
  cases L with
  | nil => simp at p
  | cons H L =>
    have j := w.in_cut o (c.swap k.alt)
    rw [union_comm t s] at j
    obtain ⟨y,x,e,l,_⟩ := (j.zero n).step
    obtain ⟨j,z,hj⟩ := (o.cover H).mp (.head _)
    have g₁ : H.zone ⊆ t := by rw [← hj]; exact w.sub j z
    have g₂ : s ∪ t ⊆ A.zone := subset_union_left.trans q.sub
    have h₁ : _ ⊂ A.zone := show H.zone ⊂ A.zone from
      ⟨g₁.trans (subset_union_right.trans g₂),by
        obtain ⟨i,v⟩ := m
        exact fun bad => disjoint_left.mp c.disjoint v (g₁ (bad (g₂ (mem_union_left _ v))))⟩
    rw [e] at q
    rcases q.awake l x k a h₁ with l|⟨Y,u,g⟩
    · exact Or.inl ((w.exact _).mpr ⟨j,z,hj.symm ▸ l⟩)
    exact Or.inr ⟨_,u,(w.exact _).mpr ⟨j,z,hj.symm ▸ g⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem choose_block {α : Type} {p r l m : List α} {x : α}
    (e : p ++ x :: r = l ++ m) :
    (∃ t, l = p ++ x :: t) ∨ ∃ t, p = l ++ t ∧ m = t ++ x :: r := by
  rcases List.append_eq_append_iff.mp e with ⟨t,n,g⟩ | h
  case inr => exact Or.inr h
  cases t with
  | nil =>
    simp only [List.append_nil,List.nil_append] at n g
    exact Or.inr ⟨[],by simp [n,g]⟩
  | cons y s =>
    obtain ⟨rfl,_⟩ := List.cons.inj g
    exact Or.inl ⟨s,n⟩

end FastLDMI.Arms
