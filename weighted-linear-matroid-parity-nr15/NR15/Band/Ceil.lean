import NR15.Band.Tariffs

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

theorem lower (_r₀ : 0 < R) (n₀ : 0 < n) :
    R ≤ 2 * n * Short.slice R n := by
  rw [Short.slice]
  split
  · next h => omega
  next h =>
    have y := Bands.cover R n₀
    have v : 1 ≤ R/n := Nat.div_pos (le_of_not_gt h) n₀
    rw [Bands.count,add_mul,one_mul] at y
    have t := Nat.mul_le_mul_right n v
    linarith only [y,t]

theorem count_bound (_r₀ : 0 < R) (_n₀ : 0 < n) (x₁ : L*n ≤ 4*R) (y : R ≤ 32*(L*n))
    (f : L*m ≤ 4*N) (g : R ≤ N) :
    Bands.count m n * R ≤ 256*N := by
  have h₁ : Bands.count m n * n ≤ m+n := by
    rw [Bands.count,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have h₂ := Nat.mul_le_mul_left L h₁
  exact (Nat.mul_le_mul_left _ y).trans (by linarith only [g,h₂,x₁,f])

theorem flat (t : Batch.Tile δ 5 (r,v,v,w) x y z p) (u₁ : 0 < R)
    (f : L*v ≤ 4*R) (g : R ≤ 32*(L*v)) (h : R ≤ N)
    (h₁ : L*n ≤ 4*N) (h₂ : L*m ≤ 4*R)
    (s : 0 ≤ p) (e : 65536 * N * p ≤ R*τ) :
    Panel.FlatPrice (r,v,v,w) δ 5 n m τ := by
  have a₁ (i) (l : i ≤ n) : (Bands.count i v:ℝ)*R ≤ 256*N := by
    exact_mod_cast count_bound u₁ t.row f g ((Nat.mul_le_mul_left L l).trans h₁) h
  have a₂ (j) (l : j ≤ m) : (Bands.count j v:ℝ) ≤ 256 := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast u₁ : (0:ℝ) < R)
    exact_mod_cast count_bound u₁ t.row f g ((Nat.mul_le_mul_left L l).trans h₂) le_rfl
  intro β i j l d
  refine ⟨x,y,z,p,t,?_⟩
  change (Bands.count i v:ℝ)*(Bands.count j v*p) ≤ _
  apply le_of_mul_le_mul_left _ (by exact_mod_cast u₁ : (0:ℝ)<R)
  refine le_trans ?_ e
  cases β
  · have h₃ := mul_le_mul (a₁ _ d) (a₂ _ l) (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h₃ s]
  have h₃ := mul_le_mul (a₁ _ l) (a₂ _ d) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₃ s]


end NR15.Band
