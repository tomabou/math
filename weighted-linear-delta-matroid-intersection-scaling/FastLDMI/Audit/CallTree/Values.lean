import FastLDMI.Audit.CallTree.Events

/-! # Operational evaluations of the numerical subprograms -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Machine
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

variable {I K X A : Type} {t m : ℕ} {E : Engine t m I K X}
  {x y u v : Node t m X} {a b : Clock}
  {i j : Log E} {z : Zone} {P : Mask m}


open Steps

variable (E : Engine t m I K X) (x : Node t m X)

def count := runProg (Prog.count t) (E.live x)
def norm := runProg (Prog.normalization t m) (x.tree,E.live x)
def select := runProg (Prog.selection t m) (x.tree,E.live x,E.data.M,E.views.size x.raw)
def classify (u : ℕ) := runProg (Prog.makeZone E.n) (E.n,E.data.M,E.Q,u)
def stay (w : Window) (u : ℕ) := runProg Prog.checkZone (w.zone,E.data.M,w.initial,u)
def ceilings (c : Option ℕ) := runProg (Prog.ceilings t m) (x.tree,c)
def move (d : Fin m → ℕ) := runProg (Prog.move t m) (x.tree,d)

theorem count_eq : (count E x).numberValue = E.count x := number_dispatch_eq _ _
theorem norm_eq : (norm E x).numberValue = E.normalize x := number_dispatch_eq _ _
theorem select_eq : (select E x).numberValue = E.select x := number_dispatch_eq _ _
theorem classify_eq (u : ℕ) : (classify E u).numberValue = E.classify u := number_dispatch_eq _ _
theorem stay_eq (w : Window) (u : ℕ) : (stay E w u).numberValue = E.staying w u :=
  number_dispatch_eq _ _
theorem ceilings_eq (c : Option ℕ) : (ceilings x c).numberValue = Engine.limits x c :=
  number_dispatch_eq _ _
theorem move_eq (d : Fin m → ℕ) : (move x d).numberValue = Engine.results x d :=
  number_dispatch_eq _ _

theorem count_out : (count E x).value = (E.count x).out := (number_dispatch _ _).1
theorem norm_out : (norm E x).value = (E.normalize x).out := (number_dispatch _ _).1
theorem select_out : (select E x).value = (E.select x).out := (number_dispatch _ _).1
theorem classify_out (u : ℕ) : (classify E u).value = (E.classify u).out := (number_dispatch _ _).1
theorem stay_out (w : Window) (u : ℕ) : (stay E w u).value = (E.staying w u).out :=
  (number_dispatch _ _).1
theorem ceilings_out (c : Option ℕ) : (ceilings x c).value = (Engine.limits x c).out :=
  (number_dispatch _ _).1
theorem move_out (d : Fin m → ℕ) : (move x d).value = (Engine.results x d).out :=
  (number_dispatch _ _).1

/-- All later phases share one window, determined by the computed
counter and the classifier executed on that counter. -/
def window : Window :=
  let n := (count E x).value
  ⟨n,(classify E n).value⟩

theorem window_eq : window E x = E.window x := by
  simp only [window,count_out,classify_out,Engine.window]

end FastLDMI.CallTree
