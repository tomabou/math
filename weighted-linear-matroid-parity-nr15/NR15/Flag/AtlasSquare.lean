import NR15.Flag.AtlasFixed

/-! Access both orientations of the skew table in rectangular
work. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Atlas
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight Vault Echo
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}

def cells (N R : ℕ) := ((N:ℝ)+1)*((R:ℝ)+1)
theorem area_bounds {b : ℝ} (w : cells N R ≤ b) :
    (N:ℝ) ≤ b ∧ (R:ℝ) ≤ b ∧ (N:ℝ)*((R:ℝ)+1) ≤ b ∧ (R:ℝ)*((N:ℝ)+1) ≤ b := by
  have a : (N:ℝ)*((R:ℝ)+1) ≤ b :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans w
  have c : (R:ℝ)*((N:ℝ)+1) ≤ b := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans w
  exact ⟨(le_mul_of_one_le_right (by positivity) (by simp)).trans a,
    (le_mul_of_one_le_right (by positivity) (by simp)).trans c,a,c⟩

theorem paid_series {a : ι → ℕ} (b : Budget T)
    (h : ∀ i, (a i:ℝ) ≤ T i) : Paid F a (Palette.series ∘ a) T :=
  Paid.input.pair (Fixed.var.payTab (Fixed.num 0) Fixed.var.snd a b h)

theorem paid_square {a : ι → (ℕ × ℕ) × Grid F} (b : Budget T)
    (w : ∀ i, cells (a i).1.1 (a i).1.2 ≤ T i) :
    Paid F a (fun i => square (a i).1.1 (a i).1.2 (a i).2) T := by
  have v := fun i => area_bounds (w i)
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have h := (x.fst.fst.seq (paid_series b (fun i => (v i).1))).pair
    ((x.fst.snd.seq (paid_series b (fun i => (v i).2.1))).pair x.snd)
  let A := Ids × Ids × Grid F
  have u := h.seq (pay_block Fixed.var.fst Fixed.var.snd.fst
    (show Fixed F (fun _ : A => (fun _ _ : ℕ => (0:F))) by circuit)
    (show Fixed F (fun z : (A × ℕ) × ℕ => z.1.1.2.2 z.1.2 z.2) by circuit) b
    (fun i => (v i).2.2.1))
  exact (h.pair u).seq (pay_block Fixed.var.fst.snd.fst Fixed.var.fst.fst Fixed.var.snd
    (show Fixed F (fun z : ((A × Grid F) × ℕ) × ℕ =>
      0 - z.1.1.1.2.2 z.2 z.1.2) by circuit) b (fun i => (v i).2.2.2))

end NR15.Flag.Ordered.Bottom.Pass.Atlas
