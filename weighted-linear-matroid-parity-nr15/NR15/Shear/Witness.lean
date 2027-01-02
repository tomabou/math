import NR15.Shear.Fits

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

def shifted (x : Chart F) (q : Grid ℤ) (t i : ℕ) :=
  if (seen x i t).1 then q t i else initial x i

theorem proof_key (z : Regular x) (d : Loose x q) : Marks (keyed x) (shifted x q) := by
  constructor
  · intro i h
    exact (tab_in (0:ℤ) (initial x) (show i < size x from h)).symm
  · intro t a i h w
    change tip x t ≠ i at w
    rw [shifted,shifted,seen_next,save,d.fixed t a i h w]
    cases r : (seen x i t).1 <;> simp only [r,w,Bool.false_eq_true,↓reduceIte]
    split <;> simp [r]
  · intro t a i h w
    change t < len x at a
    change i < size x at h
    have u := d.cover t a i h w
    change hit (bands x t) (shifted x q t i)
    unfold shifted
    split
    · exact u
    next y =>
      have s := Bool.eq_false_iff.mpr y
      have l := lower_bound z a s w
      have k := side d h le_rfl l.1
      rw [const_before d h a.le s] at u
      simp only [hit,Bool.and_eq_true,decide_eq_true_eq] at u ⊢
      exact ⟨l.2,k.trans u.2⟩


end NR15.Shear
