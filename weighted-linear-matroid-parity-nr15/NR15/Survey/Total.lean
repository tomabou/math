import NR15.Survey.Local

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Volume

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}
variable {K V J U : ℕ} {δ : ℝ}


variable {S J₀ : Set (Fin n)} {z : Ridge.Layer n}
open NR15.Descent NR15.Ascent


open NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
variable {source : Meter.Source F n} {Y : Type} {target : Actual.Middle.Target F Y n}
    {u₀ u₁ : Bank.Old F n} {b₀ b₁ : Bank.New F n}
    {s : Chain.Strip} {strips : Mem Chain.Strip} {miss : List (Fin n) → ℕ}

theorem survey_single (r : Ascent.Round source target s u₀ u₁ i t b₀ b₁ L u)
    (X : List (Fin n)) :
    payments source.scale X L ≤ total source.scale n * Ascent.low source.scale (cell u₀ i) L +
      2 * (total source.scale n * source.scale.2.2) * Ascent.missing source.scale (cell u₀ i) X L := by
  obtain ⟨_,_,_,_,_,_,_,q⟩ := r.data
  apply le_trans (round_bill source.scale X r.course.trail (fun j e => q.effect.idle j e)
    (Nat.zero_lt_of_lt r.large))
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_left ..)) le_rfl

theorem survey_all (r : Ascent.Rise source target strips d u₀ u₁ k t b₀ b₁ L u w miss)
    (X : List (Fin n)) :
    payments source.scale X L ≤ total source.scale n * w +
      2 * (total source.scale n * source.scale.2.2) * miss X := by
  induction r with
  | nil => simp [payments,credits,weigh,losses,Ridge.reverse]
  | cons _ q ih =>
    rw [credits_add,mul_add,mul_add]
    exact (Nat.add_le_add ih (survey_single q X)).trans_eq (add_add_add_comm ..)


end NR15.Volume
