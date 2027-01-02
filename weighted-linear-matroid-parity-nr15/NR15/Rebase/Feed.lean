import NR15.Rebase.Proceed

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

abbrev Feed (F : Type) := ((Offer F × Shelf F) × Census.Scan × Mem Bool) × Inputs F

def feed (u : Spec) (p : Style) (s : Shelf F)
    (b₀ b : Board) (D : Factors F) (c : Board) (D' : Factors F)
    (w : Mem ℕ) (s₀ : Mem Bool) (Y : Grid F) (a : Meter) (t : Tape)
    (rep : Horizon.Report F) : Feed F :=
  (((offer u p c D' w,s),Census.scan u b₀ a rep.2.1.1 (tests t),rep.1.1.2.2),
    inputs (Horizon.current b rep) D rep.1.1.2.1 c D' s₀ Y
      (crop b rep.2.1.1) rep.2.2.2)

def due (x : Feed F) :=
  (x.1.2.1.2.2.2 + 2) + Panel.cost x.2
def cook (x : Feed F) : Order F :=
  let a := x.1.1
  let z := x.1.2
  let r := advance a.1.1.1.1 (counter a.2) (Census.fee z.1) x.2.1.2.1
  ((a.1,r),a.2,tools (extent z.1.1.2) z.2 x.2.2.1.2.1 (load x.2))

theorem quick_cook : Quick F due (cook (F:=F)) := by
  have v := Quick.fixed (F:=F) (due (F:=F)) Fixed.var
  have n := v.first.second.first.after Census.quick_fee (fun _ => Nat.le_add_right ..)
  have e₁ := v.second.after quick_load (fun _ => Nat.le_add_left ..)
  let f := fun z : Feed F × ℕ × Payload F =>
    let a := z.1.1.1
    let x := z.1.1.2
    let r := advance a.1.1.1.1 (counter a.2) z.2.1 z.1.2.1.2.1
    ((a.1,r),a.2,tools (extent x.1.1.2) x.2 z.1.2.2.1.2.1 z.2.2)
  exact (v.pair (n.pair e₁)).thenFixed (show Fixed F f by unfold f;circuit)

def send (k : ℕ) (δ : ℝ) : Row (Feed F) (Shelf F) :=
  fun x y T => (due x:ℝ)+1 ≤ T ∧ ∃ t, serve k δ (cook x) y t ∧ t ≤ T

theorem bill_send (k : ℕ) (e : 0 < δ) : Bill F (send (F:=F) k δ) := by
  apply Bill.uniform
  intro I a y T r
  choose t q v using fun i => (r i).2
  exact ((Paid.pull quick_cook a).mono fun i => (r i).1).seq
    (((bill_serve k e).paid q).mono v)

def delivery (u : Spec) (D D' : Factors F) (h : ℕ) :=
  tall u + 2 + (2*tall u + h*((tall u+1)*(width D+width D'+4))) + 1

end Rebase
end NR15.Gate
