import NR15.Rebase.Cover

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

abbrev Order (F : Type) := (Offer F × ℕ) × Shelf F × Tools F
def command (u : Spec) (p : Style) (b : Board) (D : Factors F) (w : Mem ℕ)
    (r : ℕ) (s : Shelf F) (z : Tools F) : Order F :=
  ((offer u p b D w,r),s,z)
def localize (x : Order F) (d : Split) :=
  let y := x.1.1
  let p := y.1.1.2
  route (cap p) (tile p) d y.1.2 y.2.2 x.2.1.2 x.2.2
def shifted (x : Order F) := adjust (cuts x.2.1) (extent x.1.1.1.2)
def trigger (u : Spec) (p : Style) (r : ℕ) :=
  low p || decide (tall u * short u < scale u * r)
def signal (x : Order F) :=
  trigger x.1.1.1.1.1 x.1.1.1.1.2 x.1.2
def adapt (k : ℕ) (δ : ℝ) : Row (Order F) (Shelf F) :=
  fun x y T => ((cuts x.2.1).1:ℝ) + 1 ≤ T ∧ ∃ p t,
    sequence k δ (localize x (shifted x)) p t ∧ t ≤ T ∧ shelf x.1.2 (shifted x) p = y
def serve (k : ℕ) (δ : ℝ) : Row (Order F) (Shelf F) :=
  fun x y T => 1 ≤ T ∧ if signal x then reset k δ x.1.1 y T else adapt k δ x y T

theorem bill_adapt (k : ℕ) (e : 0 < δ) : Bill F (adapt (F:=F) k δ) := by
  apply Bill.uniform
  intro I a y T r
  choose p t f g v using fun i => (r i).2
  have b₁ : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (r i).1
  have z := ((show Fixed F (fun x : Order F => (cuts x.2.1,extent x.1.1.1.2)) by circuit).paid a b₁)
  have w := z.seq ((Paid.pull quick_adjust (fun i => (cuts (a i).2.1,extent (a i).1.1.1.2))).mono
    (fun i => (r i).1))
  have u := Paid.input.pair w
  have y₁ := (u.thenFixed (show Fixed F (fun z : Order F × Split => localize z.1 z.2)
    by circuit) b₁).seq (((bill_sequence k e).paid f).mono g)
  exact ((u.pair y₁).thenFixed (show Fixed F (fun z : (Order F × Split) × Mem (Page F) =>
    shelf z.1.1.1.2 z.1.2 z.2) by circuit) b₁).congr v

theorem bill_serve (k : ℕ) (e : 0 < δ) : Bill F (serve (F:=F) k δ) := by
  have h : Bill F (fun x : Order F => reset k δ x.1.1) := by
    apply Bill.uniform
    intro I a b T r
    exact Paid.input.fst.fst.seq ((bill_reset k e).paid r)
  refine Bill.by_flag signal (by circuit) h (bill_adapt k e) ?_
  intro x y T v
  exact ⟨v.1,fun g => by simpa only [ite_eq_left g] using v.2,
    fun g => by simpa only [ite_eq_right g] using v.2⟩

end Rebase
end NR15.Gate
