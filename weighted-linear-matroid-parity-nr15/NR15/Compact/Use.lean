import NR15.Compact.Paid

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Compact

open NR53 NR15.Shear Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k l t u N D H b c : ℕ} {δ : ℝ}
  {g : Mem Bool} {x : Chart F} {A : Grid F} {q : Grid ℤ}
variable {d : Directory}


theorem pay_output (v : ι → Pair F) (a : 0 < δ) (N D : ι → ℕ)
    (y : ∀ i, Closed (v i).1 (v i).2) (e : ∀ i, Fits (v i).2 (N i) 4 (D i))
    (p : ∀ i, area (size (v i).2) (len (v i).2) ≤ T i)
    (r : ∀ i, shortPrice δ (count (v i).1) (cols (v i).2) (len (v i).2)
      (limit (v i).2) (N i) 4 (D i) ≤ T i) :
    Paid F v (fun i => output (v i).1 (v i).2) T := by
  have b₀ : Budget T := fun i => (area_one _ _).trans (p i)
  have u (i) := (area_ok _ _).1.trans (p i)
  have z := pay_trim v b₀ (fun i => (area_ok _ _).2.1.trans (p i))
    (fun i => (Nat.cast_le.mpr (y i).toRuns.bound).trans (u i))
  have m := z.seq ((shortClaim a (fun i => trim (v i).1 (v i).2) N (fun _ => 4) D
    (fun i => (y i).fits (e i))).mono r)
  exact (Paid.input.pair m).seq (pay_merge _ b₀ u)


end NR15.Compact
