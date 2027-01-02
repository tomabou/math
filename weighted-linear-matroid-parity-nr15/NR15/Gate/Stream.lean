import NR15.Gate.Decode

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
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}

def letter (u : Spec) (d : Split) (b : Board) (t : Tape) (v : Mem (Vector F))
    (j : ℕ) : Head F :=
  ((slot b j,Back.shift (stripe u d d.1) (bar d d.1) (slot b j)),color t j,v (slot b j))

def query (u : Spec) (d : Split) (b : Board) (t : Tape) (v : Mem (Vector F)) (i : ℕ) :=
  probe (letter u d b t v (trial t i).2.1,letter u d b t v (trial t i).2.2)

def write (u : Spec) (d : Split) (b : Board) (t : Tape) (v : Mem (Vector F))
    (i : ℕ) (j : ℕ) (m : Mem (Msg F)) :=
  store (store m (2*i) (beginRoot F (j+1))) (2*i+1) (query u d b t v j)

def stream (u : Spec) (d : Split) (b : Board) (t : Tape) (v : Mem (Vector F))
    (s : Mem ℕ) : ℕ → Mem (Msg F)
  | 0 => fun _ => quit F
  | i+1 => write u d b t v i (s i) (stream u d b t v s i)
def serial (u : Spec) (d : Split) (b : Board) (t : Tape) (v : Mem (Vector F)) :=
  let z := pick b t v
  stream u d b t v z.2 z.1

abbrev Send (F : Type) := (Spec × Split) × Board × Tape × Mem (Vector F)
def send (a : Send F) := serial a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2
def getTrials (a : Send F) := tests a.2.2.1
def pickedIds (a : Send F) := pick a.2.1 a.2.2.1 a.2.2.2
def sendTo (a : Send F × ListId) :=
  stream a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2.2

theorem quick_pick : Quick F getTrials (pickedIds (F:=F)) := by
  exact quick_extract (n:=getTrials)
    (g:=fun x : Send F × ℕ => accepts x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (by circuit) (by circuit)

theorem quick_stream : Quick F (fun a : Send F × ListId => a.2.1)
    (fun a => sendTo a a.2.1) := by
  refine Quick.loop (F:=F) (X:=Send F × ListId) (s:=sendTo (F:=F)) (b:=fun a => a.2.1) (d:=fun _ => 0) (n:=fun a => a.2.1)
    (r:=fun x => let a := x.1.1.1
                 write a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2 x.1.2 (x.1.1.2.2 x.1.2) x.2)
    (by circuit) (Quick.fixed _ ?_) (Quick.fixed _ (by circuit)) (fun _ _ _ => rfl) (by simp)
  simp only [sendTo,stream]
  circuit

theorem quick_send : Quick F getTrials (send (F:=F)) := by
  have h := Quick.fixed (F:=F) (getTrials (F:=F)) Fixed.var
  exact (h.pair quick_pick).after quick_stream fun _ =>
    (picked ..).count fun _ e => (want.mp e).1


end NR15.Gate
