import NR15.Gate.Columns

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
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool} {z : ℕ × Mem ℕ}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}

abbrev Engine (F X : Type) := ((Spec × Board) × Tape × Split) × (Tags × X) × Factors F
def engine (u : Spec) (b : Board) (D : Factors F) (t : Tape) (d : Split) (a : Tags) (x : X) :
    Engine F X := (((u,b),t,d),(a,x),D)
abbrev Component (F X : Type) := Engine F X × ℕ
namespace Component
def spec (m : Component F X) := m.1.1.1.1
def board (m : Component F X) := m.1.1.1.2
def tape (m : Component F X) := m.1.1.2.1
def cuts (m : Component F X) := m.1.1.2.2
def tags (m : Component F X) := m.1.2.1.1
def value (m : Component F X) := m.1.2.1.2
def start (m : Component F X) := bar (cuts m) m.2
def stop (m : Component F X) := bar (cuts m) (m.2+1)
def rate (m : Component F X) := tall (spec m) + extent (board m) + stop m
def set (m : Component F X) :=
  settings F (spec m) (board m) (tape m) (cuts m) (tags m) (value m) m.2
def run (m : Component F X) :=
  tile (spec m) (board m) m.1.2.2 (tape m) (cuts m) (tags m) (value m) m.2

theorem quick_disk :
    Quick F rate (fun m : Component F X => (set m).files) := by
  have h := Quick.fixed (F:=F) (rate (F:=F) (X:=X)) Fixed.var
  have v (m : Component F X) : tall (spec m) ≤ rate m := by unfold rate;omega
  have z := (h.thenFixed (g:=fun m => (spec m,board m,tape m))
    (by circuit)).after quick_inks v
  have g := (h.pair z).thenFixed (g:=fun x =>
    ((tall (spec x.1),start x.1,stop x.1),x.2,(tags x.1).2)) (by circuit)
  exact g.after quick_files v

theorem quick_set : Quick F rate (set (F:=F) (X:=X)) := by
  have h := Quick.fixed (F:=F) (rate (F:=F) (X:=X)) Fixed.var
  have v (m : Component F X) : extent (board m) ≤ rate m := by unfold rate;omega
  have z := (h.thenFixed (g:=fun m => (board m,start m,stop m)) (by circuit)).after quick_panel v
  have a := (h.thenFixed (g:=fun m => (spec m,board m)) (by circuit)).after quick_sheet v
  have k := (h.pair z).thenFixed (g:=fun x =>
    (((height (spec x.1),scale (spec x.1)),start x.1,stop x.1),x.2,value x.1)) (by circuit)
  have v₀ := h.thenFixed (g:=fun m => ((stripe (spec m) (cuts m) m.2,scale (spec m)),0,0)) (by circuit)
  exact v₀.pair (k.pair (quick_disk.pair a))

theorem quick_run : Quick F rate (run (F:=F) (X:=X)) := by
  have h := Quick.fixed (F:=F) (rate (F:=F) (X:=X)) Fixed.var
  have z := (quick_set.pair h.first.second.first.first.first).after quick_init
    (fun m => show stop m ≤ rate m by unfold rate;omega)
  have e := h.thenFixed (g:=fun _ => Back.emptyIndex F) (by circuit)
  have v := h.thenFixed (g:=fun m => machine (spec m) (board m) m.1.2.2) (by circuit)
  exact (z.pair (quick_set.pair e)).pair v
end Component


end NR15.Gate
