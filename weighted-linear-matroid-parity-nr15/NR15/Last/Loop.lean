import NR15.Last.Splice

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}

open RangeCheck
def start : Answer := (Stack.zero,fun _ => 0)
def history (A : Grid F) (s z : Stack) (u : ℕ) : ℕ → Answer
  | 0 => start
  | i+1 => strip A (splice s u i (history A s z u i)) z u

def calls (s : Stack) (u : ℕ) := s.1 / (u+1) + 1
def finish (A : Grid F) (s z : Stack) (u : ℕ) :=
  history A s z u (calls s u)

theorem start_ok (A : Grid F) (s : Stack) (Q : Finset ℕ) (u : ℕ) :
    Valid A (blockSet s u 0) Q u start := by
  constructor
  · exact Nat.zero_le _
  · simp [start,Stack.zero]
  · simp [start,Stack.zero]
  · intro k h
    have : k = 0 := Nat.eq_zero_of_le_zero h
    subst k
    intro x _
    exact Subsingleton.elim _ _
  · intro _ k j c v b
    simp [blockSet,bound,support,Stack.front]

theorem history_size (A : Grid F) (s z : Stack) (u i : ℕ) :
    (history A s z u i).1.1 ≤ u := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact min_le_right _ _

theorem invariant (A : Grid F) (s : Stack) (v : Stack.Lists z Q) (u i : ℕ) :
    Valid A (blockSet s u i) Q u (history A s z u i) := by
  induction i with
  | zero => exact start_ok A s Q u
  | succ i ih =>
    exact ih.extend (strip_valid _ _ v _) (fun _ => splice_old s u i)
      (splice_in ih) (splice_fresh s u i _)

theorem last_block (w : Stack.Lists s P) (u : ℕ) : blockSet s u (calls s u) = P := by
  have e : s.1 / (u+1) < calls s u := Nat.lt_succ_self _
  have h : s.1 < calls s u * (u+1) := (Nat.div_lt_iff_lt_mul (by omega)).mp e
  change (range (min s.1 (calls s u * (u+1)))).image s.2 = P
  rw [min_eq_left h.le]
  exact w.1

theorem correct (A : Grid F) (w : Stack.Lists s P) (v : Stack.Lists z Q) (u : ℕ) :
    Correct A P Q u (finish A s z u) := by
  have h := invariant A s v u (calls s u)
  rw [last_block w] at h
  exact h.correct


end NR15.Last
