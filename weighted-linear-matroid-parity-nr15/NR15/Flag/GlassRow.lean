import NR15.Flag.GlassChain

/-! Recover every visible black row at every slot from the first-contact
array, zeroing out pairs which already belong to the same child. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}


abbrev Form (F : Type) := (ℕ × ℕ) × Replace.Packet F × Mem ℕ × Grid F
namespace Form
variable (z : Form F)
abbrev width := z.1.1
abbrev rows := z.1.2
abbrev tape := z.2.1
abbrev root := z.2.2.1
abbrev cross := z.2.2.2
def gain (u : Ids) (i j b : ℕ) : ℤ :=
  if decide (j < z.rows) || decide (z.root i = z.root j) then -1
  else endpoint z.tape u b
def costs (u : Ids) (i : ℕ) :=
  tab (0:ℤ) z.width fun j => z.gain u i j (first z.tape u j)
def row (i : ℕ) :=
  expose z.width z.tape.1 (z.cross i) (z.costs (list z.tape i) i)
def memoir :=
  tab (fun _ _ => (0:F)) z.rows z.row
def flip (d m : ℕ) (w : Mem (Rows F)) :=
  tab (fun _ _ => (0:F)) (m+1) (fun t => tab (fun _ => 0) d (fun i => w i t))
def blocks := flip z.rows z.tape.1 z.memoir

variable {z : Form F}

open scoped Classical

def Fresh (z : Form F) (t i j : ℕ) : Prop :=
  z.rows ≤ j ∧ z.root i ≠ z.root j ∧ ∀ b < t, ¬ (has z.tape i b ∧ has z.tape j b)

theorem read (a : Ordered z.width z.tape) (v : z.rows ≤ z.width)
    (h : t ≤ z.tape.1) (p : i < z.rows) (e : j < z.width) :
    z.blocks t i j = if Fresh z t i j then z.cross i j else 0 := by
  classical
  rw [blocks,flip,tab_in _ _ (Nat.lt_succ_of_le h),tab_in _ _ p,
    memoir,tab_in _ _ p,row,expose_read h e,costs, tab_in _ _ e]
  have y : (t:ℤ) ≤ z.gain (list z.tape i) i j (first z.tape (list z.tape i) j) ↔
      Fresh z t i j := by
    simp only [gain,Fresh]
    split
    next m =>
      simp only [Bool.or_eq_true,decide_eq_true_eq] at m
      omega
    next m =>
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at m
      rw [Int.ofNat_le, and_iff_right (le_of_not_gt m.1),and_iff_right m.2]
      exact Path.seen a listed (p.trans_le v) e h
  simp only [y]

end Form
end NR15.Flag.Glass
