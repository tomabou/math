import NR15.Flag.Harbor

/-! A single scan over dark axes yields exact head masses.
The resulting mask is represented in physical order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight Summit
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}



abbrev Filter := (ℕ × ℕ × ℕ) × Mem ℕ × Mem Bool
def bump (h : Mem ℕ) (i : ℕ) (v : Mem ℕ) := store v (h i) (v (h i) + 1)
def totals (h : Mem ℕ) := scan (fun _ => 0) (bump h)
def mass (a : Filter) := totals a.2.1 a.1.2.1
def selected (a : Filter) (v : Mem ℕ) (i : ℕ) :=
  decide (i ≠ a.2.1 i) && !a.2.2 i && decide (a.1.2.2 < v (a.2.1 i))
def flags (a : Filter) := tab false a.1.1 (selected a (mass a))

theorem tally (h : Mem ℕ) (r i : ℕ) :
    totals h r i = #((range r).filter fun j => h j = i) := by
  induction r with
  | zero => rw [range_zero,filter_empty,card_empty]; rfl
  | succ r e =>
    change store (totals h r) (h r) (totals h r (h r) + 1) i = _
    rw [range_add_one,filter_insert]
    by_cases u : h r = i
    · rw [ite_eq_left u,u,store_same,e,card_insert_of_notMem]
      simp
    rw [ite_eq_right u,store_other _ _ (Ne.symm u),e]

theorem flags_iff (a : Filter) (p : i < a.1.1) :
    flags a i = true ↔ i ≠ a.2.1 i ∧ a.2.2 i = false ∧ a.1.2.2 < mass a (a.2.1 i) := by
  rw [flags,tab_in _ _ p,selected]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',and_assoc]

theorem paid_flags {a : ι → Filter} (b : Budget T)
    (n : ∀ i, ((a i).1.1:ℝ) ≤ T i) (r : ∀ i, ((a i).1.2.1:ℝ) ≤ T i) :
    Paid F a (flags ∘ a) T := by
  have h : Fixed F (fun z : (Filter × ℕ) × Mem ℕ => bump z.1.1.2.1 z.1.2 z.2) := by circuit
  have v := Fixed.var.fst.snd.fst.payScan
    (show Fixed F (fun _ : Filter => fun _ : ℕ => (0:ℕ)) by circuit) h a b r
  have u : Fixed F (fun z : (Filter × Mem ℕ) × ℕ => selected z.1.1 z.1.2 z.2) := by circuit
  exact (Paid.input.pair v).seq (Fixed.var.fst.fst.fst.payTab (Fixed.bit false) u _ b n)

end NR15.Flag.Ordered.Bottom.Pass.Harbor
