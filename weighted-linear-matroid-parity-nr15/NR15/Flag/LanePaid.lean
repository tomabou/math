import NR15.Flag.LaneTray

/-! Prepare the complete event table in rows times stages. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}


variable {ι : Type*} {T : ι → ℝ} {a : ι → Tray F}

theorem fixed_read : Fixed F (read (F:=F)) := by
  let r := fun a : (Tray F × ℕ) × ℕ =>
    let x := a.1.1
    let k := a.1.2
    let t := k / stride x
    ((stage x t).1, mode x, k-stride x*t, values x t a.2, pivots x t a.2)
  exact (show Fixed F r by unfold r; circuit).seq fixed_tap

theorem fixed_hit : Fixed F (fun a : (Tray F × ℕ) × ℕ => hit a.1.1 a.1.2 a.2) := by
  let r := fun a : (Tray F × ℕ) × ℕ =>
    let x := a.1.1
    ((stage x a.2).1,mode x,level x,a.2,arm x a.2 a.1.2)
  exact (show Fixed F r by unfold r; circuit).seq fixed_answer

theorem paid_table (t : Budget T) (u : ∀ i, 0 < rows (a i))
    (w : ∀ i, Assembly.setup (problem (a i)).1 ≤ T i) :
    Paid F a (fun i => table (a i)) T := by
  refine Fixed.grid (show Fixed F (rows (F:=F)) by circuit)
    (show Fixed F (len (F:=F)) by circuit)
    (show Fixed F (fun _ : Tray F => (false,0,(0:F))) by circuit)
    fixed_hit a t ?_
  intro i
  have e : (rows (a i):ℝ) * (len (a i) + 1 : ℝ) ≤ T i := w i
  have l := (mul_le_mul_of_nonneg_left
      (show (len (a i):ℝ) ≤ (len (a i) + 1 : ℝ) by simp)
      (Nat.cast_nonneg (rows (a i)))).trans e
  exact ⟨(le_mul_of_one_le_right (Nat.cast_nonneg _) (by simp)).trans e,
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (u i))).trans l,l⟩

theorem paid_request (t : Budget T) (u : ∀ i, 0 < rows (a i))
    (w : ∀ i, Assembly.setup (problem (a i)).1 ≤ T i) :
    Paid F a (fun i => request (a i)) T :=
  ((Paid.input.pair (paid_table t u w)).thenFixed
    (show Fixed F (fun z : Tray F × Grid (Assembly.Event F) =>
      ((((rows z.1,cols z.1),len z.1,stride z.1 * len z.1),z.2,fun _ _ : ℕ => (0:F)),
       cap z.1,level z.1)) by circuit) t).pair Paid.input

end NR15.Flag.Lane
