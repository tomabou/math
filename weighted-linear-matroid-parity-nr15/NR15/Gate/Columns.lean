import NR15.Gate.Compiler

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

theorem quick_inks :
    Quick F (fun x : Spec × Board × Tape => tall x.1)
      (fun x => colorAt x.1 x.2.1 x.2.2) :=
  tab_quick (n:=fun x : Spec × Board × Tape => tall x.1)
    (z:=fun _ => false)
    (f:=fun x => if x.2 < extent x.1.2.1 then ink x.1.2.1 x.2
      else color x.1.2.2 (x.2-extent x.1.2.1)) (by circuit) (by circuit) (by circuit)

theorem quick_sheet :
    Quick F (fun x : Spec × Board => extent x.2)
      (fun x => sheet (tall x.1) (short x.1) x.2) := by
  have h := Quick.fixed (F:=F) (fun x : Spec × Board => extent x.2) Fixed.var
  have z := h.thenFixed (g:=fun x => (x.2,0,extent x.2)) (by circuit)
  exact (h.pair (z.after quick_panel fun x => le_rfl)).thenFixed
    (g:=fun x => ((tall x.1.1,x.2.1.2),(short x.1.1,x.2.2.2))) (by circuit)

theorem quick_init :
    Quick F (fun x : Back.Settings F X × Mem ℕ => x.1.high)
      (fun x => init x.1 x.2) := by
  have h := Quick.fixed (F:=F) (fun x : Back.Settings F X × Mem ℕ => x.1.high) Fixed.var
  have y := tab_quick (F:=F) (n:=fun x : Back.Settings F X × Mem ℕ => x.1.high)
    (z:=fun _ => 0) (f:=fun x => x.1.2 x.2) (by circuit) (by circuit) (by circuit)
  exact (h.pair y).thenFixed
    (g:=fun x => (x.1.1.2.1,WP.Union.start x.2,x.1.1.files)) (by circuit)

abbrev Files := (ℕ × ℕ × ℕ) × Mem Bool × Mem ℕ
def files (F : Type) [Field F] (x : Files) :=
  startFile F x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2

theorem quick_files : Quick F (fun x : Files => x.1.1) (files F) :=
  tab_quick (n:=fun x : Files => x.1.1) (z:=fun _ => (emptyHead F,0))
    (f:=fun x => (((x.2,if x.2 < x.1.1.2.2 then x.2 else 0),x.1.2.1 x.2,empty F),
      lastAt x.1.1.2.1 (x.1.2.2 x.2))) (by circuit) (by circuit) (by circuit)

theorem quick_conf :
    Quick F (fun x : Spec × Board => extent x.2) (fun x => conf x.1 x.2) := by
  have h := Quick.fixed (F:=F) (fun x : Spec × Board => extent x.2) Fixed.var
  have z := h.thenFixed (g:=fun x => (x.2,0,sources x.2)) (by circuit)
  exact (h.pair (z.after quick_panel fun x => le_rfl)).thenFixed
    (g:=fun x => ((height x.1.1,scale x.1.1),x.2)) (by circuit)


end NR15.Gate
