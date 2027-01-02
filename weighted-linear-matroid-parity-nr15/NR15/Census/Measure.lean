import NR15.Census.Lookup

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

def Measured (b c : Board) (t : Tape) (a : Meter) :=
  ∀ j ≤ tests t, ∀ β, (colored (hue c) ((rows c).filter
    (fun i => extent b ≤ i ∧ i < limit a j)) β).card ≤ usage a j β

def widthPay (u : Spec) (b : Board) (n : ℕ) :=
  (newRows b n).card * short u + (dark (newRows b n) (hue b)).card * tall u

theorem space_rows (g : Fit (tall u) (short u) b) (n : ℕ) :
    widthPay u b n ≤ Horizon.space u := by
  have e : (newRows b n).card ≤ tall u := by
    have y : newRows b n ⊆ range (extent b) := (filter_subset ..).trans (filter_subset ..)
    exact (card_le_card y).trans ((card_range _).le.trans g.bound)
  have f : (dark (newRows b n) (hue b)).card ≤ tall u :=
    (card_le_card (filter_subset ..)).trans e
  unfold widthPay Horizon.space
  nlinarith only [Nat.mul_le_mul e g.short,Nat.mul_le_mul_right (tall u) f,
    Nat.zero_le (tall u*tall u)]

theorem width_le (g : Horizon.Frame u b c D D' t a₀₀) (v : Measured b c t a₀₀)
    (y : j ≤ tests t + 1) :
    widthPay u (Horizon.part b c a₀₀ j) (extent b) ≤ Horizon.credit u a₀₀ j := by
  have z := space_rows (g.actual y).fit (extent b)
  have eq : newRows (Horizon.part b c a₀₀ j) (extent b) =
      (rows c).filter (fun i => extent b ≤ i ∧ i < Horizon.cutAt b a₀₀ j) := by
    ext i
    rw [newRows,mem_filter,mem_filter,Horizon.part,Crop.in_row (g.range y).2]
    tauto
  cases j with
  | zero =>
    have h : newRows (Horizon.part b c a₀₀ 0) (extent b) = ∅ := by
      rw [eq]
      exact eq_empty_of_forall_notMem fun _ h => (mem_filter.mp h).2.2.not_ge (mem_filter.mp h).2.1
    simp [widthPay,h,dark,Horizon.credit]
  | succ j =>
    rw [Horizon.credit,ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,Horizon.charge]
    refine le_min ?_ z
    rw [widthPay,eq]
    exact Nat.add_le_add (Nat.mul_le_mul (v j (by omega) false) (by omega))
      (Nat.mul_le_mul_right _ (v j (by omega) true))

end Census
end NR15.Gate
