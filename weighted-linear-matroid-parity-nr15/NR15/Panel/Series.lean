import NR15.Panel.Area
import NR53.SumTab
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
namespace Panel
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}


/-- The inner program is independent of the proof-side list of prices. -/
def series (n : X → ℕ) (z : X → Y₀) (p : Row (X × ℕ) Y₀) :
    Row X (Mem Y₀) :=
  fun a y T => 1 ≤ T ∧ ∃ t : ℕ → ℝ, ∃ g : ℕ → Y₀,
    (∀ j < n a, 1 ≤ t j ∧ p (a,j) (g j) (t j)) ∧
      (∑ j ∈ range (n a), t j) ≤ T ∧ tab (z a) (n a) g = y

theorem bill_series {n : X → ℕ} {z : X → Y₀} {p : Row (X × ℕ) Y₀}
    (h : Fixed F n) (g : Fixed F z) (q : Bill F p) :
    Bill F (series n z p) := by
  apply Bill.uniform
  intro I a y T r
  have b : Budget T := fun i => (r i).1
  choose t f v e l using fun i => (r i).2
  exact (Paid.sumTab (n:=fun i => n (a i)) (U:=t) (f:=f) b
    (fun i j d => (v i j d).1) 1 (by simpa using e) (h.paid a b) (g.paid a b)
    (q.paid (fun j => (v _ _ j.2.isLt).2))).congr l

end Panel
end NR15.Gate
