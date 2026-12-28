import GMP.Shortcut.Accounting
import GMP.Enumerate.Exact
import GMP.SpanCheck.Exact

/-!
# Exact scalar cost through each stopping point

None of the four formulae on the right uses the length of a trace.
They only use input dimensions, tentative cardinalities and the
numbers of strict parent links followed by the scans.
These are statistics of one execution, computed here for analysis.
-/

namespace GMP.Shortcut

open GMP.Execution

def sizeCharge (m : ℕ) (x : GMP.Input) : ℕ :=
  let q := (decode m (Screen.front.eval x).1.1.2).card
  31 + 10*x.1 + 96*m + 33*q + 7*Screen.totalDepth x m m

def spanCharge (up : Bool) (m : ℕ) (x : GMP.Input) : ℕ :=
  let q := (decode m ((SpanCheck.front up).eval x).1.1.2).card
  let parents := (Screen.run (SpanCheck.select up) x).1.2.1.1
  18 + 10*x.1 + (if up then 155 else 159)*m + 31*q +
    7*(SpanCheck.trialDepth up x m + SpanCheck.frozenDepth x parents m)

def lastCharge (L m : ℕ) (x : GMP.Input) : ℕ :=
  if m ≤ L then
    13 + 7*m + 2^m*(17 + 10*x.1 + 57*m) + 33*Enumerate.acceptedSum x m +
      7*Enumerate.depthSum x m
  else 9 + 3*m

/-- The first successful check is the last one charged. -/
def formula (L m : ℕ) (x : GMP.Input) : List ℕ :=
  step Screen.front x (sizeCharge m x) <|
  step (SpanCheck.front false) x (spanCharge false m x) <|
  step (SpanCheck.front true) x (spanCharge true m x) <|
  step (Enumerate.front L) x (lastCharge L m x) []

variable {n m : ℕ} (G : Instance (Fin n) (Fin m)) (L : ℕ)

theorem formula_eq :
    charges (tests L) (GMP.encode G) = formula L m (GMP.encode G) := by
  have a : (Screen.front.eval (GMP.encode G)).2.length + 2 =
      sizeCharge m (GMP.encode G) := Screen.exact_price G
  have b (up : Bool) : ((SpanCheck.front up).eval (GMP.encode G)).2.length + 2 =
      spanCharge up m (GMP.encode G) := SpanCheck.exact_price up G
  have d : ((Enumerate.front L).eval (GMP.encode G)).2.length + 2 =
      lastCharge L m (GMP.encode G) := Enumerate.exact_price G L
  have last := account (fs:=[]) (more:=[]) G (enumeration_ok L) d rfl
  have third := account G (span_ok true) (b true) last
  have second := account G (span_ok false) (b false) third
  exact account G size_ok a second

theorem evaluated (p : GraphicCode) :
    ∀ z, (compile (tests L) p).Executes (GMP.encode G) z →
      z.2.length = (formula L m (GMP.encode G)).sum +
        later p (GMP.encode G) (inspect (tests L) (GMP.encode G)).answer := by
  intro z run
  exact (pieces G (tests_ok L) p run).trans
    (congrArg (fun c : List ℕ => c.sum +
      later p (GMP.encode G) (inspect (tests L) (GMP.encode G)).answer) (formula_eq G L))

/-- For a raw endpoint array the sum of the displayed charges and
the continuation cost on a miss is exactly the executed trace length. -/
theorem exact_price {a : Array ℕ} (h : Endpoints.Valid n m a) (p : GraphicCode) :
    ∀ z, (compile (tests L) p).Executes (n,a) z →
      z.2.length = (formula L m (n,a)).sum +
        later p (n,a) (inspect (tests L) (n,a)).answer := by
  have paid := evaluated (Endpoints.graph h) L p
  rw [Endpoints.roundtrip h] at paid
  exact paid

end GMP.Shortcut
