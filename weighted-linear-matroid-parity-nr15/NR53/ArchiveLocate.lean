import NR53.ArchiveIndex

/-! Sorted right endpoints and binary search in the per-axis file of immutable segments. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]
variable {q : File X} {X₀ : Type} {a : X}

section

abbrev Segments (X : Type) := File (ℕ × ℕ × X)
variable {p : Segments X}

def beyond (p : Segments X) (k i : ℕ) := decide (k < (p.2 i).2.1)
def locate (p : Segments X) (k : ℕ) := cut p.1 (beyond p k)
def atPart (p : Segments X) (k i : ℕ) : Option (X × ℕ) :=
  let a := p.2 i
  if i < p.1 ∧ a.1 ≤ k then some (a.2.2,k-a.1) else none
def part (p : Segments X) (k : ℕ) := atPart p k (locate p k)

structure Sorted (p : Segments X) (l : ℕ) : Prop where
  last : ∀ i < p.1, (p.2 i).2.1 ≤ l
  mono : ∀ i j, i ≤ j → j < p.1 → (p.2 i).2.1 ≤ (p.2 j).2.1

theorem Sorted.grow (w : Sorted p l) (h : l ≤ m) (a : X) :
    Sorted (snoc p (l,m,a)) m := by
  constructor
  · intro i r
    change i < p.1+1 at r
    by_cases t : i = p.1
    · subst i;rw [snoc_get]
    rw [snoc_prior _ (show i < p.1 by omega)]
    exact (w.last i (by omega)).trans h
  intro i j a b
  change j < p.1+1 at b
  rcases a.eq_or_lt with rfl|e
  · exact le_rfl
  rw [snoc_prior _ (show i < p.1 by omega)]
  by_cases t : j = p.1
  · subst j;rw [snoc_get];exact (w.last i e).trans h
  rw [snoc_prior _ (show j < p.1 by omega)]
  exact w.mono _ _ e.le (by omega)

theorem Sorted.split (w : Sorted p l) (k : ℕ) :
    Split p.1 (beyond p k) (locate p k) := by
  apply split_of_monotone
  intro i j a b h
  exact decide_eq_true (lt_of_lt_of_le (of_decide_eq_true h) (w.mono _ _ a b))

theorem Sorted.stop (w : Sorted p l) (h : l ≤ k) : locate p k = p.1 := by
  apply Split.exact
  exact ⟨le_rfl,fun i r => decide_eq_false (not_lt.mpr ((w.last i r).trans h)),
    fun i r t => False.elim (t.not_ge r)⟩

end

/-! Adding a segment has no effect below its lower bound. Queries above the last bound still fall back to the original pile. -/
section
variable {p : Segments X} (w : Sorted p l)

include w

theorem Sorted.locate_new (a : X) (h : k < m) :
    locate (snoc p (l,m,a)) k = locate p k := by
  have r := w.split k
  apply Split.exact
  refine ⟨r.bound.trans (Nat.le_succ _),?_,?_⟩
  · intro i e
    rw [beyond,snoc_prior _ (e.trans_le r.bound)]
    exact r.before i e
  intro i e t
  change i < p.1+1 at t
  by_cases b : i = p.1
  · subst i;rw [beyond,snoc_get];exact decide_eq_true h
  rw [beyond,snoc_prior _ (show i < p.1 by omega)]
  exact r.after i e (by omega)

theorem Sorted.part_grow (a : X) (d : l ≤ m) (k : ℕ) :
    part (snoc p (l,m,a)) k =
      if l ≤ k ∧ k < m then some (a,k-l) else part p k := by
  unfold part
  by_cases u : k < m
  · rw [w.locate_new a u]
    by_cases e : l ≤ k
    · rw [w.stop e]
      simp [atPart,snoc_get,e,u,show (snoc p (l,m,a)).1 = p.1+1 from rfl]
    have c := (w.split k).bound
    rcases c.eq_or_lt with c|c
    · rw [c]
      simp [atPart,snoc_get,e]
    simp [atPart,snoc_prior _ c,e,c,show (snoc p (l,m,a)).1 = p.1+1 from rfl,
      c.trans (Nat.lt_succ_self p.1)]
  rw [(w.grow d a).stop (not_lt.mp u),w.stop (d.trans (not_lt.mp u))]
  simp [atPart,u]

omit w in
theorem part_zero (h : p.1 = 0) (k : ℕ) : part p k = none := by simp [part,atPart,h]

end

end NR53.Front.Archive
