import NR15.Track.Ask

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

abbrev Delta (F : Type) := Request F × Horizon.Report F × Change F
def delta (x : Request F) (q : Horizon.Report F) (b : Board) (D : Factors F)
    (s : Mem Bool) (Y : Grid F) : Delta F := (x,q,(b,D),s,Y)
def target (x : Delta F) := x.2.2.1.1
def ceil (x : Delta F) := ceiling (target x) x.2.2.2.1 x.2.1.2.2.1
def input (x : Delta F) :=
  let r := x.1
  let a := r.1
  let y := r.2
  feed (plan a.1.1) (mode a.1.1) a.2.2 a.1.2 y.1.1 y.1.2
    (target x) x.2.2.1.2 (ceil x) x.2.2.2.1 x.2.2.2.2 y.2.2 y.2.1 x.2.1

def prep (x : Delta F × Shelf F) : Panel.Record F :=
  ((cap (mode x.1.1.1.1.1),target x.1),cuts x.2,x.2.2)
def task (x : Delta F × Shelf F) : Alight.Input F (Glass F) :=
  ((fees x.1.1.1.1.1,target x.1),(x.1.2.2.1.2,inspect (prep x)),ceil x.1,cuts x.2)
def pass (x : Delta F × Shelf F × Alight.Result) : Cache F :=
  (Horizon.renew (plan x.1.1.1.1.1) x.1.2.1 (target x.1) x.2.2,x.2.1)

def slope (x : Delta F) := extent (target x)
def lift (x : Delta F × Shelf F) := slope x.1 + reads (prep x)
def close (x : Delta F) := tall (plan x.1.1.1.1) + slope x

theorem quick_ceil : Quick F slope (ceil (F:=F)) :=
  (Quick.fixed _ (show Fixed F (fun x : Delta F =>
    (target x,x.2.2.2.1,x.2.1.2.2.1)) by circuit)).after quick_ceiling fun _ => le_rfl

theorem quick_input : Quick F slope (input (F:=F)) := by
  let f := fun z : Delta F × Mem ℕ =>
    let x := z.1
    let a := x.1.1
    let y := x.1.2
    feed (plan a.1.1) (mode a.1.1) a.2.2 a.1.2 y.1.1 y.1.2
      (target x) x.2.2.1.2 z.2 x.2.2.2.1 x.2.2.2.2 y.2.2 y.2.1 x.2.1
  exact ((Quick.fixed _ Fixed.var).pair quick_ceil).thenFixed
    (show Fixed F f by unfold f;circuit)

theorem quick_task : Quick F lift (task (F:=F)) := by
  have t := Quick.fixed (F:=F) (lift (F:=F)) Fixed.var
  have e := (t.thenFixed (show Fixed F (@prep F) by circuit)).after quick_inspect
    (fun _ => Nat.le_add_left ..)
  have g := t.first.after quick_ceil (fun _ => Nat.le_add_right ..)
  exact ((t.first.first.first.first.first.thenFixed (g:=fees) (by circuit)).pair
    (t.first.thenFixed (g:=target) (by circuit))).pair
      ((t.first.second.second.first.second.pair e).pair
        (g.pair (t.second.thenFixed (g:=cuts) (by circuit))))

theorem quick_pass : Quick F (fun z : Delta F × Shelf F × Alight.Result => close z.1) pass := by
  let f := fun z : Delta F × Shelf F × Alight.Result =>
    (plan z.1.1.1.1.1,keep (target z.1) z.2.2.1,z.1.2.1.1.2)
  have t := Quick.fixed (F:=F) (fun z : Delta F × Shelf F × Alight.Result => close z.1)
    Fixed.var
  have a := (t.thenFixed (show Fixed F f by unfold f;circuit)).after quick_restore fun _ => le_rfl
  exact (a.pair t.second.second.second).pair t.second.first

end Track
end NR15.Gate
