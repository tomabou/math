import NR15.Horizon.Whole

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

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}
variable {g₀ : Horizon.Frame u b c D D' t a₁} {z : Alight.Result} {z₁ : ℝ}

namespace Horizon

abbrev Desk (F X : Type) :=
  (Spec × Board × Board) × (Factors F × Tape × Meter) × Split × X
def desk (u : Spec) (b c : Board) (D' : Factors F) (t : Tape) (a₁ : Meter) (d : Split) (x : X) :
    Desk F X := ((u,b,c),(D',t,a₁),d,x)
abbrev Job (F X : Type) := Desk F X × Tags × ℕ
def segment (z : Job F X) := part z.1.1.2.1 z.1.1.2.2 z.1.2.1.2.2 z.2.2
def leg (z : Job F X) : New.Task F × Mem ℕ :=
  (((z.1.1.1,segment z),z.1.2.1.1,extent z.1.1.2.1),z.2.1.2)
def meet (z : Job F X × New.Refill F) :=
  let t₁ := deck z.1.1.2.1.2.1 z.1.1.2.1.2.2 z.1.2.2
  let d₁ := enlarged z.1.1.2.2.1 (extent (segment z.1))
  let n := keep (segment z.1) z.2.2.1
  let b := z.1.1.1.2.1
  let a := (expand b n z.1.2.1.1,z.2.2.2)
  engine z.1.1.1.1 n z.1.1.2.1.1 t₁ d₁ a (view z.1.1.2.2.2 (extent b) (segment z.1) z.2.1)
abbrev Report (F : Type) := Response × (ℕ × Mem Bool) × Mem ℕ × Mem (WP.Vector F)
def write (z : Job F X) (y : New.Refill F) (r : Response) : Report F :=
  (r,(extent (segment z),y.2.1),y.2.2,y.1)
def spanOf (z : Job F X) := extent (segment z) + (z.1.2.2.1.1+1)
def billAt (z : Job F X) := spanOf z + (tall z.1.1.1+extent z.1.1.2.1)
def mark (z : Job F X) (r : Response) : Tags :=
  (restore z.1.1.1 z.1.1.2.1 r.2,z.2.1.2)

theorem fixed_leg : Fixed F (@leg F X) := by circuit

theorem quick_meet :
    Quick F (fun z : Job F X × New.Refill F => spanOf z.1) meet := by
  let n := fun z : Job F X × New.Refill F => spanOf z.1
  have v := Quick.fixed (F:=F) n Fixed.var
  have e := v.first.thenFixed (g:=segment (F:=F) (X:=X)) (by circuit)
  have f₁ := e.after quick_marks (fun _ => Nat.le_add_right ..)
  have g := (e.pair v.second.second.first).thenFixed (g:=fun z => keep z.1 z.2) (by circuit)
  have y := (v.first.first.first.second.first.pair (g.pair v.first.second.first.first)).after
    quick_expand (fun _ => Nat.le_add_right ..)
  have d₁ := (v.first.first.second.second.first.pair
    (e.thenFixed (g:=extent) (by circuit))).after quick_enlarged (fun _ => Nat.le_add_left ..)
  exact ((v.pair g).pair (d₁.pair (y.pair f₁))).thenFixed
    (g:=fun o => engine o.1.1.1.1.1.1 o.1.2 o.1.1.1.1.2.1.1
      (deck o.1.1.1.1.2.1.2.1 o.1.1.1.1.2.1.2.2 o.1.1.1.2.2)
      o.2.1 (o.2.2.1,o.1.1.2.2.2)
      ((o.1.1.1.1.2.2.2,extent o.1.1.1.1.1.2.1),o.2.2.2,o.1.1.2.1))
    (by circuit)
end Horizon

end NR15.Gate
