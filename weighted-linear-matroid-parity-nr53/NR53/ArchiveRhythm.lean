import NR53.ArchiveIndex
import NR53.Cabinet

/-! The timestamps of pushes are shared by every axis in a group. Between pushes a zero length remains zero, while a positive length grows at unit speed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}

abbrev Times := File (ℕ × ℕ)

def start : Times := nil (0,0)
def atTime (q : Times) (i : ℕ) := (q.2 i).1

def saved (l : ℕ) (q : Times) (k : ℕ) :=
  if k = 0 then longer l (atTime q k) else atTime q k - atTime q (k-1)

def added (l : ℕ) (q : Times) (k : ℕ) :=
  longer l (atTime q 0) + (atTime q k - atTime q 0)

structure Earlier (q : Times) (t : ℕ) : Prop where
  bound : ∀ i < q.1, atTime q i < t
  first : ∀ i < q.1, atTime q 0 ≤ atTime q i

variable {q : Times}

theorem before_push (q : Times) (t σ : ℕ) :
    atTime (snoc q (t,σ)) q.1 = t := by rw [atTime,snoc_get]

theorem before_prior (h : i < q.1) (t σ : ℕ) :
    atTime (snoc q (t,σ)) i = atTime q i := by rw [atTime,snoc_prior _ h];rfl

theorem Earlier.advance (h : Earlier q t) (u : ℕ) : Earlier q (t+u) :=
  ⟨fun i c => (h.bound i c).trans_le (Nat.le_add_right _ _),h.first⟩

theorem Earlier.push (h : Earlier q t) (a : 0 < u) (σ : ℕ) :
    Earlier (snoc q (t,σ)) (t+u) := by
  constructor
  · intro i b
    change i < q.1+1 at b
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ b) with r|rfl
    · rw [before_prior r];exact (h.advance _).bound i r
    rw [before_push];omega
  intro i b
  change i < q.1+1 at b
  by_cases l : q.1 = 0
  · rw [show i = 0 by omega]
  have k : 0 < q.1 := by omega
  rw [before_prior k]
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ b) with r|rfl
  · rw [before_prior r];exact h.first i r
  rw [before_push];exact (h.bound 0 k).le

end NR53.Front.Archive
