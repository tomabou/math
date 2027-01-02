import NR15.Volume.Estimate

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


def rate (δ : ℝ) (N H : ℕ) := ((H*H:ℕ):ℝ)^δ * (128*logFactor N:ℕ)

theorem rate_pos (g : 0 ≤ δ) (w : 0 < H) (N : ℕ) : 1 ≤ rate δ N H :=
  one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.mul_pos w w)) g)
    (Nat.one_le_cast.mpr (by have := logFactor_pos N; omega))

theorem time (d₀ : 0 ≤ δ) (y : 0 < H)
    (q : K ≤ N) (s : t ≤ N) (e : 1 ≤ N) (r : l ≤ N)
    (w : n ≤ N) (g : u ≤ N) (V D : ℕ) :
    Compact.bill δ n u l t H N D V K ≤ rate δ N H * work N t K l V H D := by
  have m : (1:ℝ) ≤ ((H*H:ℕ):ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (Nat.mul_pos y y)) d₀
  have z := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (rough q s e r w g V H D))
    (zero_le_one.trans m)
  rw [Nat.cast_add,Nat.cast_mul (128*logFactor N) (work ..),←mul_assoc,mul_add] at z
  apply le_trans _ z
  unfold Compact.bill Shear.area Shear.shortPrice
  rw [← Nat.cast_add,← Nat.cast_add]
  exact add_le_add (le_mul_of_one_le_left (by positivity) m) le_rfl


end NR15.Volume
