import NR15.Tier.ThinRate
/-! The cost applies to both outer sides without a restriction on
the number of white columns or external rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Thin
open NR53 Real NR15.Root.Bands NR15.Root.Short
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R H D n : ℕ} {θ δ q : ℝ}


section
variable {r h d c m : I → ℕ} {t : I → ℝ} (p : 0 < δ)
    (v : ∀ i, Fits (r i) (h i) (t i)) (w : ∀ i, m i ≤ h i)
include p v w

theorem tiles (d c : I → ℕ) :
    Tiles r d c m r h (fun _ => 1) (fun i => level (r i) (h i))
      (fun i => level (r i) (h i)) (fun i => unit (r i) (h i) (t i) δ)
      (fun i => fee (r i) (h i) (d i) (c i) (t i) δ) 1 δ := by
  have u (i) := Nat.zero_lt_of_lt (v i).scale
  have a (i) := level_pos (v i).scale (v i).pos
  have b (i) : level (r i) (h i) ≤ (↑(1:ℕ):ℝ) := by simpa using (v i).angle
  have e (i) := pow_level (v i).scale (v i).pos
  exact ⟨p,u,fun i => u i,fun i => (v i).pos,
    ⟨fun _ => zero_le_one,fun _ => by norm_num,fun _ => by rw [rpow_one]⟩,
    ⟨a,b,fun i => (e i).ge⟩,⟨a,b,fun i => (Nat.cast_le.mpr (w i)).trans_eq (e i).symm⟩,
    fun i => (v i).tile,fun i => (v i).log_unit p,fun i => (v i).total p⟩

theorem paid {X : Type} {α : I → X} {M N : I → Grid F}
    (T : I → ℝ) (ok : ∀ i, fee (r i) (h i) (d i) (c i) (t i) δ ≤ T i)
    (xr : Paid F α r T) (xh : Paid F α h T) (xd : Paid F α d T)
    (xm : Paid F α m T) (xc : Paid F α c T)
    (xM : Paid F α M T) (xN : Paid F α N T) :
    Paid F α (fun i => Rect.multiply (M i) (N i) (d i) (m i) (c i)) T := by
  have e := tiles p v w d c
  exact Tiles.multiply {e with total := fun i => (e.total i).trans (ok i)} xr xd xr xh xm xc xM xN

end
end NR15.Tier.Thin

