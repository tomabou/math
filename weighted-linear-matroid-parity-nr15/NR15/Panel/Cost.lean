import NR15.Panel.Action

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


abbrev Append (F : Type) :=
  (Page F × ListId) × (ℕ × ℕ) × Mem Bool × Grid F × Grid F × Grid F
def append (x : Append F) :=
  combine x.1.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 x.1.2
def size (x : Append F) := len x.1.1 + x.1.2.1
def pace (x : Append F) := size x + x.2.1.1

theorem quick_after (G H : Append F → Grid F) (x : Fixed F G) (y : Fixed F H) :
    Quick F pace (fun a => after a.1.1 a.1.2 (G a) (H a)) := by
  let d := fun z : Append F × ℕ =>
    if z.2 < len z.1.1.1 then G z.1 z.2 else H z.1 (z.1.1.2.2 (z.2-len z.1.1.1))
  have f₁ : Fixed F d := by
    have t := Fixed.var (F:=F) (X:=Append F × ℕ)
    simpa only [d,decide_eq_true_eq] using (show Fixed F (fun z : Append F × ℕ => decide (z.2 < len z.1.1.1)) by circuit).branch
      ((t.fst.seq x).get t.snd) ((t.fst.seq y).get (show Fixed F (fun z : Append F × ℕ => z.1.1.2.2 (z.2-len z.1.1.1)) by circuit))
  exact (tab_quick (F:=F) (n:=size) (z:=fun _ => zeroRow F) (f:=d)
    (by circuit) (by circuit) f₁).enlarge (fun _ => Nat.le_add_right ..)

theorem quick_append : Quick F pace (append (F:=F)) := by
  let m := fun x : Append F => x.2.1.1
  have v := Quick.fixed (F:=F) (pace (F:=F)) (show Fixed F (size (F:=F)) by circuit)
  have s := tab_quick (F:=F) (n:=m) (z:=fun _ => 0)
    (f:=fun x => start x.1.1.1 x.1.1.2 x.1.2.1.2 x.1.2.2.1 x.2)
    (by unfold m;circuit) (by circuit) (by circuit)
  have a₀ := tab_quick (F:=F) (n:=m) (z:=fun _ => zeroRow F)
    (f:=fun z => if z.1.2.2.1 z.2 || decide (z.1.2.1.2 ≤ z.2)
      then z.1.2.2.2.1 z.2 else z.1.1.1.2.1 z.2)
    (by unfold m;circuit) (by circuit) (by circuit)
  have e := quick_after (F:=F) (fun x => x.1.1.2.2.1) (fun x => x.2.2.2.2.1) (by circuit) (by circuit)
  have f₁ := quick_after (F:=F) (fun x => x.1.1.2.2.2) (fun x => x.2.2.2.2.2) (by circuit) (by circuit)
  exact (v.pair (s.enlarge (fun _ => Nat.le_add_left ..))).pair
    ((a₀.enlarge (fun _ => Nat.le_add_left ..)).pair (e.pair f₁))
end Panel
end NR15.Gate
