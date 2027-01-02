import NR15.Rebase.Reset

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
namespace Rebase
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

def reset (k : ℕ) (δ : ℝ) : Row (Offer F) (Shelf F) :=
  fun x y T => (cost x:ℝ)+1 ≤ T ∧ ∃ t p, replace k δ x p t ∧ t ≤ T ∧
    shelf 0 (order x) p = y

theorem bill_reset (k : ℕ) (s : 0 < δ) : Bill F (reset (F:=F) k δ) := by
  apply Bill.uniform
  intro I a y T r
  choose t p e g v using fun i => (r i).2
  have d₀ := (Paid.pull (quick_order (F:=F)) a).mono fun i => (r i).1
  have b₁ : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (r i).1
  have l := ((bill_replace k s).paid e).mono g
  exact ((d₀.pair l).thenFixed (show Fixed F (fun z : Split × Mem (Page F) =>
    shelf 0 z.1 z.2) by circuit) b₁).congr v

def basic (u : Spec) (φ : ℝ) := 1 + (Census.segments u:ℝ)*φ
def rebuild (u : Spec) (ξ : ℝ) := (tall u:ℝ)*short u*ξ

theorem covers (h : Fit (tall u) (short u) b)
    (v : 0 < short u) (y : 4*(tall u:ℝ)+1 ≤ φ) :
    (Census.time u b:ℝ)+1 ≤ basic u φ := by
  have p : (1:ℝ) ≤ Census.segments u := by
    exact_mod_cast (show 1 ≤ Census.segments u by unfold Census.segments;omega)
  have q₁ : (extent b:ℝ) ≤ tall u := by exact_mod_cast h.bound
  have x₁ : (1:ℝ) ≤ tall u := by exact_mod_cast (v.trans_le h.short)
  have z : (Census.segments u:ℝ)+1 ≤ 2*Census.segments u := by linarith
  have y₁ := mul_le_mul z (add_le_add_left q₁ 1) (by positivity) (by positivity)
  have y₂ : 2*((tall u:ℝ)+1) ≤ φ := by linarith
  unfold Census.time basic
  push_cast
  linarith only [y₁,mul_le_mul_of_nonneg_left y₂ (Nat.cast_nonneg (α:=ℝ) (Census.segments u))]

structure Rebuild (u : Spec) (p : Style) (D : Factors F) (k : ℕ) (δ : ℝ)
    (M q : ℕ) (φ ξ : ℝ) : Prop where
  size : Census.Size (tall u) (short u) M q (scale u)
  rate : 4*(tall u:ℝ)+1 ≤ φ
  unit : 0 ≤ ξ
  light : low p = true → FlatPrice (dims p.2 D) δ k M q φ
  full : low p ≠ true → (tall u:ℝ)+1 ≤ rebuild u ξ ∧
    FlatPrice (dims p.2 D) δ k (tall u) (short u) (rebuild u ξ)

end Rebase
end NR15.Gate
