import NR15.Census.Proper

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
open Panel
namespace Census
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}
variable {b₁ : Board} {D₀ : Factors F} {j₀ : ℕ}
variable {a₀₀ : Meter} {rep : Horizon.Report F} {ζ ρ μ ν : ℕ}
variable {d₁ : Split} {w₀₀ : Mem ℕ}
variable {h₁ : Horizon.Frame u b c D D' t a₀₀}

/-- Prices per position and cumulative mass. No division in the executable rule. -/
abbrev Profile := (Spec × Board) × Mem Bool
def profile (u : Spec) (b : Board) : Profile := ((u,b),Alight.chosen b)
def partCost (z : Profile) (i : ℕ) :=
  short z.1.1 + (if shadow z.1.2 i then tall z.1.1 else 0) +
    (if z.2 i && ink z.1.2 i then tall z.1.1 else 0)
def mass (z : Profile) (n : ℕ) := ∑ i ∈ range n, partCost z i
def weight (z : Profile) := tall z.1.1 * short z.1.1
def test (z : (Profile × ℕ) × ℕ) :=
  decide (scale z.1.1.1.1 * mass z.1.1 z.2 < z.1.2 * weight z.1.1)
def crossing (z : Profile) (j : ℕ) :=
  seek test (z,j) (extent z.1.2)
def cut (z : Profile) (j : ℕ) := max (sources z.1.2) (crossing z j)
def segments (u : Spec) := 3*scale u + 1
def divide (z : Profile) : Split :=
  (segments z.1.1,tab 0 (segments z.1.1+1) (cut z))
def balanced (u : Spec) (b : Board) := divide (profile u b)

variable {z : Profile}
theorem edge (z : Profile) (e : j ≤ segments z.1.1) :
    bar (divide z) j = cut z j := tab_in _ _ (Nat.lt_succ_of_le e)

theorem mass_le (z : Profile) (e : i ≤ j) : mass z i ≤ mass z j :=
  sum_le_sum_of_subset (range_mono e)

theorem passed (v : i < extent z.1.2) (h : sources z.1.2 ≤ i) :
    i < cut z j ↔ scale z.1.1 * mass z i < j * weight z := by
  have y := seek_spec test (z,j) (extent z.1.2)
  refine ⟨fun p => ?_,fun r =>
    lt_of_lt_of_le (y.2 i v (decide_eq_true r)) (le_max_right ..)⟩
  have u₁ : i < crossing z j := (lt_max_iff.mp p).resolve_left h.not_gt
  have l : scale z.1.1 * mass z (crossing z j - 1) < j * weight z :=
    of_decide_eq_true (y.1 ((Nat.zero_le i).trans_lt u₁))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (mass_le _ (by omega))) l

theorem ordered (z : Profile) (l : i ≤ j) : cut z i ≤ cut z j := by
  unfold cut
  apply max_le_max_left
  have v := seek_le test (z,i) (extent z.1.2)
  by_cases t : crossing z i = 0
  · rw [t];omega
  have e : scale z.1.1 * mass z (crossing z i-1) < i * weight z :=
    of_decide_eq_true ((seek_spec test (z,i) (extent z.1.2)).1 (Nat.pos_of_ne_zero t))
  have h := (seek_spec test (z,j) (extent z.1.2)).2 (crossing z i-1)
    (by change crossing z i ≤ _ at v;omega) (decide_eq_true (e.trans_le (Nat.mul_le_mul_right _ l)))
  change crossing z i - 1 < crossing z j at h
  omega

end Census
end NR15.Gate
