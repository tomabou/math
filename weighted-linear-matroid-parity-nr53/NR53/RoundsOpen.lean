import NR53.RoundsData
import NR53.FirstRoom

/-! Initialization ends with the initial maximum tie and the price-tree cleanup. No extra movement is run or charged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
variable {s : State F} {j : ℕ} {t : Trial F}

open Phase.Trial Ordinary

def opening (δ : ℝ) (t : Trial F) := t.reserveAt δ

theorem square_open (e : 0 < δ) :
    Square (fun i : Trial F => i.task.1.rows+i.task.2.1+2) (opening δ) := by
  refine ⟨fun i => by omega,fun i => ?_⟩
  have a : i.task.1.rows+i.task.2.1+2 ≤ i.maxRow := i.room.2.2.2.2.2.2.2.1
  exact (i.rect_le a (a.trans i.room.2.2.2.2.2.2.1)).trans (i.input_le e)

theorem unpack_cost (e : 0 < δ) : Paid F input task (opening (F:=F) δ) := by
  have h := (square_open (F:=F) e).budget
  have a := Fixed.var (F := F) (X := Input F × Carry F)
  have x := a.fst
  have y := a.snd.snd.snd
  have r := (x.fst.fst.inc y.fst.fst).inc y.fst.fst
  have p := x.fst.snd.inc y.fst.fst
  have u := Fixed.var (F := F) (X := (Input F × Carry F) × ℕ)
  have f := Fixed.by_test (u.snd.lt u.fst.fst.fst.snd)
    ((Fixed.num 4).scale (u.fst.fst.snd.snd.get u.snd)) (.int 0)
  have w := p.payTab (.int 0) f input h (fun i =>
    (i.line_le (show i.task.1.pairs ≤ i.maxSpan by unfold Trial.maxSpan spanSize; omega)).trans (i.input_le e))
  have q : Paid F input task (fun i => i.reserveAt δ) :=
    (((r.pair p).paid input h).pair ((y.fst.snd.paid input h).pair w)).pair (y.snd.paid input h)
  exact q

theorem open_cost (e : 0 < δ) :
    Paid F input (fun i : Trial F => (i.task,Launch.prepare i.task)) (opening δ) := by
  have q := square_open (F:=F) e
  have a := unpack_cost (F:=F) e
  have s (i : Trial F) : Legs.startBill δ (Launch.data i.task) ≤ opening δ i :=
    envelope_mono e (show i.task.1.rows ≤ i.maxRow by unfold maxRow;omega)
      (show spanSize i.task.1 ≤ i.maxSpan by unfold maxSpan;omega)
  have u := (a.fst.pair a.snd.snd.fst).seq
    ((Legs.paid_opening e (fun i : Trial F => Launch.data i.task)
      (fun i => i.starts.pos) (fun i => i.starts.basis)).mono s)
  have v := a.fst.fst.fst.pair (u.fst.snd.pair a.snd)
  have z := v.seq (Forest.paid_simplify (w:=fun i => (Launch.prepare i.task).1.2)
    (t:=fun i => i.task.2) (m:=fun i => i.task.1.rows) q (fun _ => by omega) (fun _ => by omega))
  exact a.pair (u.fst.pair (u.snd.pair z))

theorem initial_cost (e : 0 < δ) :
    Paid F input (fun i : Trial F => (i.task,init i.task)) (opening δ) := by
  have p := open_cost (F:=F) e
  have w (i : Trial F) : (2:ℝ)*spanSize i.task.1 ≤ opening δ i := by
    have c := i.line_le (show 2*spanSize i.task.1 ≤ i.maxSpan by unfold maxSpan;omega)
    push_cast at c
    exact c.trans (i.input_le e)
  have y := p.seq (paid_register.mono w)
  exact p.fst.pair (p.snd.fst.pair (p.snd.snd.snd.snd.pair y))

end NR53.Branched.Rounds
