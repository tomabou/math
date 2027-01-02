import NR15.Panel.Threshold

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


abbrev Tools (F : Type) := ((ℕ × Mem Bool) × Mem Bool) × Payload F
abbrev Portion (F : Type) := Stop F × Tools F
def tools (n : ℕ) (mask s : Mem Bool) (z : Payload F) : Tools F := (((n,mask),s),z)

def pivots (z : Portion F) := pivot z.2.1.1.2 z.1.1.2.2.1 z.1.1.2.2.2
def args (z : Portion F) : Append F :=
  ((z.1.2,pivots z),(extent z.1.1.2.1.1,z.2.1.1.1),z.2.1.2,z.2.2)
def push (z : Portion F) : Stop F := (z.1.1,append (args z))
def effort (z : Portion F) := pace (args z) + z.1.1.2.2.2

theorem quick_push : Quick F effort (push (F:=F)) := by
  have t := Quick.fixed (F:=F) (effort (F:=F)) Fixed.var
  have p₁ := (t.second.first.first.second.pair t.first.first.second.second).after quick_pivot
    (fun _ => Nat.le_add_left ..)
  have q₁ : Quick F effort (args (F:=F)) :=
    (t.first.second.pair p₁).pair (((t.first.first.second.first.first.thenFixed
      (g:=extent) (by circuit)).pair t.second.first.first.first).pair
      (t.second.first.second.pair t.second.second))
  exact t.first.first.pair (q₁.after quick_append (fun _ => Nat.le_add_right ..))

def renew (k : ℕ) (δ : ℝ) : Row (Portion F) (Page F) :=
  fun z y T => (effort z : ℝ)+1 ≤ T ∧ finalize k δ (push z) y T

theorem bill_renew (k : ℕ) (s : 0 < δ) :
    Bill F (renew (F:=F) k δ) := by
  apply Bill.uniform
  intro I a y T r
  exact ((Paid.pull quick_push a).mono (fun i => (r i).1)).seq
    ((bill_finalize _ s).paid fun i => (r i).2)

end Panel
end NR15.Gate
