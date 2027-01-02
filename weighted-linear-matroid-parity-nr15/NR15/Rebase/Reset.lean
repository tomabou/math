import NR15.Rebase.Shelf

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

abbrev Offer (F : Type) := ((Spec × Style) × Board) × Factors F × Mem ℕ
def offer (u : Spec) (p : Style) (b : Board) (D : Factors F) (w : Mem ℕ) :
    Offer F := (((u,p),b),D,w)
def what (x : Offer F) := low x.1.1.2
def order (x : Offer F) := Census.balanced x.1.1.1 x.1.2
def cost (x : Offer F) := Census.time x.1.1.1 x.1.2

def startAll (x : Offer F) :=
  let b := x.1.2
  (material b x.2.2 (sources b) (extent b),mkDriver x.1.1.2.2 b x.2.1)
def startEach (x : Offer F) (d : Split) :=
  start x.1.1.2.2 x.1.2 x.2.1 x.2.2 d

def all (k : ℕ) (δ : ℝ) : Row (Offer F) (Mem (Page F)) :=
  fun x y T => ∃ a, perform (kernel F) k δ (startAll x) a T ∧ y = repeated x.1.1.1 a
def each (k : ℕ) (δ : ℝ) : Row (Offer F) (Mem (Page F)) :=
  fun x y T => (cost x:ℝ)+1 ≤ T ∧ spread k δ (startEach x (order x)) y T
def replace (k : ℕ) (δ : ℝ) : Row (Offer F) (Mem (Page F)) :=
  fun x y T => 1 ≤ T ∧ if what x then each k δ x y T else all k δ x y T

theorem bill_all (k : ℕ) (s : 0 < δ) : Bill F (all (F:=F) k δ) := by
  apply Bill.uniform
  intro I a y T r
  choose z e g using r
  have b₁ : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (e i).1
  have l := ((show Fixed F (@startAll F) by circuit).paid a b₁).seq
    ((bill_perform (kernel F) k s).paid e)
  exact (l.thenFixed Fixed.var.empty b₁).congr (fun i => (g i).symm)

theorem quick_order : Quick F cost (order (F:=F)) :=
  (Quick.fixed _ (show Fixed F (fun x : Offer F => (x.1.1.1,x.1.2)) by circuit)).after
    Census.quick_balanced fun _ => le_rfl

theorem bill_each (k : ℕ) (s : 0 < δ) : Bill F (each (F:=F) k δ) := by
  apply Bill.uniform
  intro I a y T r
  have b₁ : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (r i).1
  have z := Paid.input.pair ((Paid.pull quick_order a).mono (fun i => (r i).1))
  exact (z.thenFixed (show Fixed F (fun x : Offer F × Split => startEach x.1 x.2)
    by circuit) b₁).seq ((bill_spread k s).paid fun i => (r i).2)

theorem bill_replace (k : ℕ) (s : 0 < δ) : Bill F (replace (F:=F) k δ) := by
  refine Bill.by_flag what (by circuit) (bill_each k s) (bill_all k s) ?_
  intro x y T v
  exact ⟨v.1,fun g => by simpa only [ite_eq_left g] using v.2,fun g => by simpa only [ite_eq_right g] using v.2⟩

end Rebase
end NR15.Gate
