import NR15.Ages.Mask

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tenure

open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {p d D i j k l s e a h R b u n : ℕ} {c : Mem ℕ}



/-- Cell i measures elapsed time since the cut at level i+1. The
ordinary cut at the root has no clock. -/
def latest (p : ℕ) (c : Mem ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => if p^d ≤ c d then d+1 else latest p c d

def pool (d : ℕ) (c : Mem ℕ) : ℕ := ∑ i ∈ range d, c i

def Fresh (p d : ℕ) (c : Mem ℕ) := ∀ i < d, c i ≤ 2*p^i

theorem latest_le (p : ℕ) (c : Mem ℕ) (d : ℕ) : latest p c d ≤ d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [latest];split <;> omega

theorem alive (a : latest p c d ≤ i) (g : i < d) : c i < p^i := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [latest] at a
    split at a
    · omega
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ g) with rfl | r
    · omega
    exact ih a r

theorem ran (h : 0 < latest p c d) :
    p^(latest p c d - 1) ≤ c (latest p c d - 1) := by
  induction d with
  | zero => simp [latest] at h
  | succ d ih =>
    rw [latest] at h ⊢
    split
    · simpa using (by assumption : p^d ≤ c d)
    exact ih (by split at h <;> first | contradiction | assumption)

/-- Remove every expiring level. Any extra levels opened during
inspection only increase the available credit. -/
def revise (d k u : ℕ) (c : Mem ℕ) : Mem ℕ :=
  tab 0 d (fun i => if i < k then 0 else c i + u)

theorem revised (g : i < d) :
    revise d k u c i = if i < k then 0 else c i+u := tab_in _ _ g

theorem fresh (h : latest p c d ≤ k) (q : 0 < p) (w : u ≤ 1 + p^k) :
    Fresh p d (revise d k u c) := by
  intro i g
  rw [revised g]
  split
  · exact Nat.zero_le _
  next f =>
    have a := alive (h.trans (le_of_not_gt f)) g
    have b := Nat.pow_le_pow_right q (le_of_not_gt f)
    omega


end NR15.Tenure
