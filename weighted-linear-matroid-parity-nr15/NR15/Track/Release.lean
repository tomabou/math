import NR15.Track.Transfer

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
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (Gate.rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
open Panel
open Rebase
namespace Track
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}
variable {b₁ : Board} {D₀ : Factors F} {j₀ : ℕ}
variable {a₀₀ : Meter} {rep : Horizon.Report F} {ζ ρ μ ν : ℕ}
variable {d₁ : Split} {w₀₀ : Mem ℕ}
variable {h₁ : Horizon.Frame u b c D D' t a₀₀}
variable {z₀ : ℕ × ℕ × ℕ} {d₂ : Split} {ξ χ₀ : ℝ}
variable {p₁ : Style} {s₁ s₂ : Shelf F}
variable {c₀ : Board} {D₁ : Factors F}
variable {rep₁ : Horizon.Report F} {z : Alight.Result}
variable {kit : Kit} {level : Level} {cache cache' : Cache F}
  {pos : 0 < δ}

def regular (l : Kit) :=
  Census.segments (plan l) * Alight.flat (fees l) +
    (tall (plan l) * (2*Alight.size (fees l) false) +
      short (plan l) * (2*Alight.size (fees l) true))

def service (l : Kit) (τ : ℝ) :=
  (tall (plan l):ℝ) + Horizon.pledge (plan l) τ (regular l) + Census.segments (plan l) + 1

theorem Context.fare_le (e : Context kit level) (v n : ℕ) :
    Alight.fare (fees kit) v n level.τ ≤ Horizon.pledge (plan kit) level.τ v + n := by
  unfold Alight.fare Horizon.pledge Horizon.cash
  rw [e.height]
  have p := zero_le_one.trans e.one
  have h : 0 ≤ (↑(2*Gate.height (plan kit)+5):ℝ)*v*level.τ := by positivity
  linarith only [h]

theorem Context.closing (e : Context kit level)
    (f : Fit (tall (plan kit)) (short (plan kit)) b)
    (g : (blackSites b).card ≤ short (plan kit)) (l : d.1 = Census.segments (plan kit))
    (p : Alight.work (fees kit) b D w (sites b) + Horizon.value (plan kit) c D a.1 ≤ m) :
    costAll (fees kit) b D w d level.τ + Horizon.capital (plan kit) level.τ c D a ≤
      Horizon.pledge (plan kit) level.τ m + service kit level.τ := by
  let u := plan kit
  have h : volumeAll (fees kit) b D w d + Horizon.value u c D a.1 ≤ regular kit + m := by
    unfold volumeAll Alight.volume
    rw [add_assoc]
    refine Nat.add_le_add ?_ p
    rw [regular,l]
    exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ (sites_le f))
      (Nat.mul_le_mul_right _ g)) _
  have y := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h)
    (Horizon.cash_nonneg u e.one)
  have t₀ := e.fare_le (volumeAll (fees kit) b D w d) d.1
  rw [l] at t₀
  rw [costAll,Alight.bill,e.n,l,service]
  unfold Horizon.capital
  unfold Horizon.pledge at t₀ ⊢
  push_cast at y
  dsimp only [u] at *
  linarith only [t₀,y]

end Track
end NR15.Gate
