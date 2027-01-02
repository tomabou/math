import NR15.Band.Parameters

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Band


open NR53 Real NR15.Root
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {N R G W i j k h L m n r a b c v w : ℕ} {g l z η x y p ε δ τ ρ : ℝ}

open Short (Sizes level)
variable {h₀ : Case R G z η}
open WP
variable {D : Root.Port.Factors F}
open Root.Port (width)
open Gate

variable {s : Setup N R G h z η δ}

theorem paid_kit (F : Type) [Field F] [DecidableEq F] {N R G h : I → ℕ} {T : I → ℝ}
    (g : ∀ i, 0 < G i) (u : ∀ i, G i ≤ R i) (t : ∀ i, (R i:ℝ)+1 ≤ T i) :
    Paid F (fun i => baseData (N i) (R i) (G i) (h i))
      (fun i => kit (N i) (R i) (G i) (h i)) T := by
  have b : Budget T := fun i => le_trans (le_add_of_nonneg_left (by positivity)) (t i)
  have a := Paid.input (F:=F) (a:=fun i => baseData (N i) (R i) (G i) (h i)) (T:=T)
  have v (i) := aux_size (R:=R i) (g i)
  have y (i) : (aux (R i) (G i):ℝ) ≤ T i := by
    refine (Nat.cast_le.mpr (v i).2).trans ?_; push_cast;exact t i
  have p := (a.thenFixed fixed_aux b).seq (paid_roof F _ b (fun i => (v i).1) y)
  have q := p.seq (paid_roof F _ b (fun i => roof_pos _) (fun i =>
    (Nat.cast_le.mpr (roof_le (v i).1)).trans (y i)))
  have w (i) : (G i:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (u i)).trans ((le_add_of_nonneg_right zero_le_one).trans (t i))
  have r := a.snd.fst.seq (paid_roof F _ b g w)
  exact ((a.pair (r.pair q)).thenFixed fixed_make b).congr fun i => make_eq _ _ _ _


end NR15.Band
