import FastLDMI.Blocking.FixedLayer

/-! Changing the current base uses the charged compressed pivoting procedure.
The terminal mask is monotonically decreasing. Pair masks compose by symmetric
difference, which is materialized with one linear scan after returning. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Fixed
open LDMI HI Finset MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    {M : LDMI.Mat (Axes T I) K} {live t u : Finset T} {s q : Finset I}
    {tt : Axis T} {ii : Axis I} {z : Schedule T I (HI.Code.Bank I)}
    {g : Kernels} {ε X Y C D : ℝ} {cap n : ℕ}


open scoped symmDiff

/-- Build the requested principal set. -/
def request (tt : Axis T) (ii : Axis I) (t : Finset T) (s : Finset I) :
    Result (Finset (Axes T I)) :=
  Cells.mask (tt.sum (ii.sum ii)) (Cells.pair t s)

/-- Dense terminal deletion. -/
def remove (tt : Axis T) (live t : Finset T) : Result (Finset T) :=
  Cells.mask tt fun x => Cells.conj (Cells.atMask live x) (Cells.neg (Cells.atMask t x))

/-- Compose the two returned sets. -/
def combine (tt : Axis T) (ii : Axis I) (t u : Finset T) (s q : Finset I) :
    Result (Finset T × Finset I) :=
  let a := Cells.mask tt fun x => Cells.disj (Cells.atMask t x) (Cells.atMask u x)
  let b := Cells.mask ii fun x => Cells.parity (Cells.atMask s x) (Cells.atMask q x)
  ⟨(a.value, b.value), a.cost + b.cost + 1⟩

def advanceState (g : Kernels) (tt : Axis T) (ii : Axis I) (M : LDMI.Mat (Axes T I) K)
    (live : Finset T) (a : Move T I) :
    Result (LDMI.Mat (Axes T I) K × Finset T) :=
  let m := request tt ii a.terminals a.pairs
  let b := AxisPivot.run g (tt.sum (ii.sum ii)) M m.value
  let l := remove tt live a.terminals
  ⟨(b.value.2, l.value), m.cost + b.cost + l.cost + 5⟩

abbrev Answer (T I : Type) := Finset T × Finset I × ℕ

def emptyAnswer (tt : Axis T) (ii : Axis I) : Result (Answer T I) :=
  let a := Cells.mask tt fun _ => Cells.off
  let b := Cells.mask ii fun _ => Cells.off
  ⟨(a.value,b.value,0), a.cost+b.cost+5⟩

def append (tt : Axis T) (ii : Axis I) (a : Move T I) (b : Answer T I) :
    Result (Answer T I) :=
  let m := combine tt ii a.terminals b.1 a.pairs b.2.1
  ⟨(m.value.1, m.value.2, a.p.gains + b.2.2), m.cost + 3⟩

/-- The recursion counter bounds the number of successful layers. -/
def loop (g : Kernels) (tt : Axis T) (ii : Axis I) :
    ℕ → LDMI.Mat (Axes T I) K → Finset T → ℕ → Result (Answer T I)
  | 0, _, _, _ =>
    let r := emptyAnswer tt ii
    ⟨r.value, r.cost+1⟩
  | fuel+1, M, live, cap =>
    if cap = 0 then
      let r := emptyAnswer tt ii
      ⟨r.value, r.cost+2⟩
    else
      let x := search g tt ii M live cap
      match x.value with
      | none =>
        let r := emptyAnswer tt ii
        ⟨r.value, r.cost + x.cost + 3⟩
      | some a =>
        let y := advanceState g tt ii M live a
        let z := loop g tt ii fuel y.value.1 y.value.2 (cap - a.p.gains)
        let r := append tt ii a z.value
        ⟨r.value, x.cost + y.cost + z.cost + r.cost + 9⟩

def solve (g : Kernels) (tt : Axis T) (ii : Axis I)
    (M : LDMI.Mat (Axes T I) K) (live : Finset T) (cap : ℕ) :=
  loop g tt ii cap M live cap

end
end FastLDMI.Blocking.Fixed
