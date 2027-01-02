import NR15.Rebase.Both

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

abbrev Kit := Spec × Style × Fees
abbrev Cache (F : Type) := Tags × Shelf F
def plan (l : Kit) := l.1
def mode (l : Kit) := l.2.1
def fees (l : Kit) := l.2.2

/-- All real and proof-side parameters below are for costing only. -/
structure Level where
  M : ℕ
  q : ℕ
  K : ℕ
  φ : ℝ
  ψ : ℝ
  ξ : ℝ
  τ : ℝ

structure Context (l : Kit) (a : Level) : Prop where
  size : Census.Size (tall (plan l)) (short (plan l)) a.M a.q (scale (plan l))
  n : baseN (fees l) = tall (plan l)
  q : baseQ (fees l) = short (plan l)
  height : Alight.heap (fees l) = Gate.height (plan l)
  bound : (Census.segments (plan l)+3) * tall (plan l) < 2^Gate.height (plan l)
  len : (cap (mode l):ℝ) ≤ a.τ
  one : 1 ≤ a.τ
  rows : 0 ≤ a.ψ
  unit : 0 ≤ a.ξ

structure Tariff (l : Kit) (a : Level) (D : Factors F) (k : ℕ) (δ : ℝ) : Prop where
  rates : Rates (plan l) D δ k a.τ
  quoted : Quoted (fees l) D δ k a.τ
  quote : Quote (plan l) (mode l) D k δ a.M a.q a.K a.φ a.ψ a.ξ

structure Running (l : Kit) (a : Level) (b : Board) (D : Factors F) (s : Cache F) : Prop where
  tag : Archive b D s.1
  store : Stocked (plan l) (mode l) a.M a.q b D s.1.2 s.2
  fit : Fit (tall (plan l)) (short (plan l)) b
  black : (blackSites b).card ≤ short (plan l)

def reserve (l : Kit) (a : Level) (s : Cache F) :=
  funds (plan l) a.ψ a.ξ s.2
def potential (l : Kit) (a : Level) (b : Board) (D : Factors F) (s : Cache F) :=
  Horizon.capital (plan l) a.τ b D s.1 + reserve l a s

variable {kit : Kit} {level : Level} {cache : Cache F}
theorem Context.large (e : Context kit level) : tall (plan kit) < 2^Gate.height (plan kit) :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) e.bound

theorem Context.nonneg (e : Context kit level) (b : Board) (D : Factors F) (s : Cache F) :
    0 ≤ potential kit level b D s :=
  add_nonneg (mul_nonneg (by positivity) (Horizon.cash_nonneg _ e.one))
    (funds_nonneg _ _ e.rows e.unit)

theorem Running.prepared (v : Running kit level b D cache) (e : Context kit level)
    (z : Horizon.Frame (plan kit) b c D D' t a₀₀)
    (f : Rates (plan kit) D' δ k level.τ) :
    Horizon.Prepared (plan kit) b c D D' t a₀₀ (cuts cache.2) (sensor F)
      (probe (mode kit) b cache.2) δ k level.τ := by
  refine ⟨z,f,v.store.cut,?_,?_,e.len,v.store.exact.diagonal v.store.cut⟩
  · rw [v.store.amount,Census.segments];have := e.size.scale;omega
  rw [v.store.amount];exact e.bound

end Track
end NR15.Gate
