import NR53.ArchiveIndex

/-! Store only nonzero corrections, each with its slot and cumulative sum. Read the last correction at or before a requested slot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}

section

abbrev Deltas (F : Type) := File (ℕ × F × F)

def empty (F : Type) [Field F] : Deltas F := nil (0,0,0)

def running (d : Deltas F) := if d.1 = 0 then 0 else (d.2 (d.1-1)).2.2

def change (d : Deltas F) (k : ℕ) (a : F) := snoc d (k,a,running d + a)

def update [DecidableEq F] (d : Deltas F) (k : ℕ) (a : F) :=
  if a = 0 then d else change d k a

def past (d : Deltas F) (k i : ℕ) := decide (k < (d.2 i).1)
def rank (d : Deltas F) (k : ℕ) := cut d.1 (past d k)
def decode (d : Deltas F) (k j : ℕ) : F × F :=
  let y := d.2 (j-1)
  if j = 0 then (0,0) else (if y.1 = k then y.2.1 else 0,y.2.2)
def pairAt (d : Deltas F) (k : ℕ) := decode d k (rank d k)

structure Ordered (d : Deltas F) (k : ℕ) : Prop where
  bound : ∀ i < d.1, (d.2 i).1 < k
  strict : ∀ i j, i < j → j < d.1 → (d.2 i).1 < (d.2 j).1

variable {d : Deltas F} (h : Ordered d n)
include h

theorem Ordered.grow (a : F) : Ordered (change d n a) (n+1) := by
  constructor
  · intro i t
    change i < d.1+1 at t
    rw [change]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t) with u|rfl
    · rw [snoc_prior _ u];exact (h.bound i u).trans (Nat.lt_succ_self _)
    rw [snoc_get];exact Nat.lt_succ_self _
  intro i j r t
  change j < d.1+1 at t
  have b := Nat.le_of_lt_succ t
  rw [change,snoc_prior _ (r.trans_le b)]
  rcases lt_or_eq_of_le b with u|rfl
  · rw [snoc_prior _ u];exact h.strict i j r u
  rw [snoc_get];exact h.bound i r

theorem Ordered.split (k : ℕ) : Split d.1 (past d k) (rank d k) := by
  apply split_of_monotone
  intro i j l t a
  rcases lt_or_eq_of_le l with u|rfl
  · exact decide_eq_true ((of_decide_eq_true a).trans (h.strict _ _ u t))
  exact a

end

/-! A binary search on a previous slot has exactly the same cut before and after the correction file grows. -/
section
variable {d : Deltas F} (h : Ordered d n)

section

include h

theorem Ordered.right (t : n ≤ k) : rank d k = d.1 := by
  apply Split.exact
  refine ⟨le_rfl,?_,fun _ a b => (b.not_ge a).elim⟩
  intro i m
  exact decide_eq_false ((h.bound _ m).le.trans t |>.not_gt)

theorem Ordered.trailing (t : n ≤ k) : pairAt d k = (0,running d) := by
  rw [pairAt,h.right t]
  by_cases b : d.1 = 0
  · simp [decode,running,b]
  have z := (h.bound (d.1-1) (by omega)).trans_le t
  simp only [decode,running,ite_eq_right b,ite_eq_right z.ne]

end

/-! A new slot returns its own coefficient together with the new prefix sum. A zero update performs no insertion. -/
section

include h

theorem Ordered.last_rank (a : F) : rank (change d n a) n = d.1+1 := by
  apply Split.exact
  refine ⟨le_rfl,?_,fun i u v => (Nat.not_lt_of_ge u v).elim⟩
  intro i t
  rw [past,change]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ t) with q|rfl
  · rw [snoc_prior _ q]
    exact decide_eq_false (h.bound i q).le.not_gt
  rw [snoc_get]
  exact decide_eq_false (lt_irrefl _)

variable [DecidableEq F]

theorem Ordered.updated (a : F) : Ordered (update d n a) (n+1) := by
  unfold update
  split
  · exact ⟨fun i m => (h.bound _ m).trans (Nat.lt_succ_self n),h.strict⟩
  exact h.grow a

theorem Ordered.latest (a : F) : pairAt (update d n a) n = (a,running d+a) := by
  unfold update
  split
  next z => rw [z,add_zero]; exact h.trailing le_rfl
  rw [pairAt,h.last_rank]
  simp [decode,change]

end

end

end NR53.Front.Archive
