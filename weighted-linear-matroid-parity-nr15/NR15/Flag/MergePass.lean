import NR15.Flag.MergeEnd

/-! Successive blocks have disjoint, possibly truncated ranges.
Every pass doubles the sorted run length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Merge
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w : ℕ}
    {q : Mem ℤ} {x g : Mem ℕ}
    {ι : Type*} {T : ι → ℝ}


def start (n w i : ℕ) := min n (w*i)
def runs (q : Mem ℤ) (x : Mem ℕ) (n w : ℕ) :=
  ∀ i, Up q x (start n w i) (start n w (i+1))

def put (q : Mem ℤ) (x : Mem ℕ) (n w i : ℕ) :=
  combine q x (start n (2*w) i) (start n w (2*i+1)) (start n (2*w) (i+1))

def through (q : Mem ℤ) (x : Mem ℕ) (n w : ℕ) :=
  scan (fun _ => 0) (put q x n w)

theorem mono (d : i ≤ j) : start n w i ≤ start n w j :=
  min_le_min_left _ (Nat.mul_le_mul_left _ d)

theorem even : start n (2*w) i = start n w (2*i) := by
  unfold start; rw [show 2*w*i=w*(2*i) by ring]

theorem copied (h : runs q x n w) :
    Piece q x (put q x n w i g) (start n (2*w) i) (start n (2*w) (i+1)) ∧
    ∀ j, j < start n (2*w) i ∨ start n (2*w) (i+1) ≤ j → put q x n w i g j = g j := by
  rw [put,even,even (i:=i+1),show 2*(i+1)=2*i+1+1 by omega]
  exact merged (mono (Nat.le_succ _)) (mono (Nat.le_succ _)) (h _) (h _)

theorem Piece.replace {y z : Mem ℕ} (h : Piece q x y a b)
    (e : ∀ i < b, z i = y i) : Piece q x z a b := by
  constructor
  · intro i j p u v
    rw [e j v,e i (u.trans_lt v)]
    exact h.up _ _ p u v
  · intro i p u
    obtain ⟨j,v,d,r⟩ := h.seen _ p u
    exact ⟨j,v,d,(e _ d).trans r⟩
  intro i p u
  obtain ⟨j,v,d,r⟩ := h.fromSource _ p u
  exact ⟨j,v,d,r.trans (e _ u).symm⟩

theorem written (h : runs q x n w) (u : i < t) :
    Piece q x (through q x n w t) (start n (2*w) i) (start n (2*w) (i+1)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases a : i = t
    · subst i; exact (copied h).1
    have b : i < t := by omega
    exact (ih b).replace fun j r => (copied h).2 _ (Or.inl (r.trans_le (mono b)))

theorem length : start n (2*w) (i+1) - start n (2*w) i ≤ 2*w := by
  unfold start
  rw [Nat.mul_succ]
  omega

theorem start_le : start n w i ≤ n := min_le_left _ _

def count (n w : ℕ) := n/(2*w)+1
def pass (q : Mem ℤ) (x : Mem ℕ) (n w : ℕ) := through q x n w (count n w)

theorem top (u : 0 < w) (p : count n w ≤ t) : start n (2*w) t = n := by
  apply min_eq_left
  exact (Nat.lt_mul_div_succ n (by omega : 0 < 2*w)).le.trans (Nat.mul_le_mul_left _ p)

theorem sorted (u : 0 < w) (h : runs q x n w) : runs q (pass q x n w) n (2*w) := by
  intro i
  rcases lt_or_ge i (count n w) with d|d
  · exact (written h d).up
  rw [top u d,top u (Nat.le_succ_of_le d)]
  intro i j a b d; omega

end NR15.Flag.Merge
