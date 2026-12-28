import GMP.Near.Route.Base
import GMP.Near.Fixed.Compile

/-!
# Scalar realization of routing geometry

The power subroutine has a fixed limit, including for invalid candidate
ports. Every leaf, depth, address and jump is read by scalar code.
-/

namespace GMP.Near.Route

open GMP.Cost GMP.Near.Sample GMP.Near.Virtual GMP.Near.Jump GMP.Near.Fixed

def powerKey (p : Token) := if p.2 ≤ 36 then p.1^p.2 else 1

def readPower (p : Token) :=
  branch (Cost.le p.2 36) (fun _ => Jump.power 36 p) (fun _ => ret 1)

variable {F : Type} [Field F] [DecidableEq F]

def powerFormula : Formula F powerKey where
  run := readPower
  check := .branch (.idx .le (.snd .arg) (.lit .index 36))
    (exprPower 36) (.value .index (.lit .index 1))
  value := by
    rintro ⟨D,k⟩
    by_cases small : k ≤ 36
    · simp [readPower,branch,Cost.le,powerKey,small,(power_spec D small).1]
    simp [readPower,branch,Cost.le,powerKey,small,ret]

def pieceFormula : Formula F (fun y : Frame × Code => piece y.1 y.2) := by fixed_formula

def bottomFormula : Formula F (fun y : Frame × ℕ × ℕ =>
    bottomCell y.1 y.2.1 y.2.2) := by fixed_formula

def alignment (y : Frame × ℕ × ℕ) :=
  y.1.dep y.2.1 % powerKey (y.1.D,y.2.2)

def alignmentFormula : Formula F alignment := by fixed_formula [powerFormula (F := F)]

def inPort (x : Frame) (v k d : ℕ) :=
  if alignment (x,v,k) = 0 then band v k (d-1) else relay v k d

def outPort (x : Frame) (v k d : ℕ) :=
  if alignment (x,v,k) = 0 then band v k d else relay v k d

def inputList (y : Frame × Code) : Quad :=
  let x := y.1
  let q := y.2
  let v := q.1
  let k := q.2.2.1
  let d := q.2.2.2
  let u := x.par v
  if q.2.1 = 0 then
    (term v false,term v true,full (x.down v false),full (x.down v true)) else
  if q.2.1 = 1 then one null else
  if q.2.1 = 2 then
    if d = 1 then
      if k = 0 then three (term u false) (term u true) (full (sibling x v))
      else one (band v (k-1) x.D)
    else two (spine v k d) (inPort x u k d)
  else if q.2.1 = 3 then
    one (if d = 2 then band v k 1 else spine v k (d-1))
  else one (inPort x u k d)

def outputList (y : Frame × Code) : Quad :=
  let x := y.1
  let q := y.2
  let v := q.1
  let k := q.2.2.1
  let d := q.2.2.2
  let left := x.down v false
  let right := x.down v true
  if q.2.1 = 0 then two (full (x.par v)) (band (sibling x v) 0 1) else
  if q.2.1 = 1 then three (full v) (band left 0 1) (band right 0 1) else
  if q.2.1 = 2 then
    (band v (k+1) 1,spine v k 2,outPort x left k (d+1),outPort x right k (d+1))
  else if q.2.1 = 3 then two (spine v k (d+1)) (band v k d)
  else two (outPort x left k d) (outPort x right k d)

def inputFormula : Formula F inputList := by fixed_formula [alignmentFormula (F := F)]
def outputFormula : Formula F outputList := by fixed_formula [alignmentFormula (F := F)]

variable {x : Frame} {p : Code}

theorem Good.scale (h : Good x p) : p.2.2.1 ≤ 36 := by
  cases h with
  | full _ | term _ _ => exact Nat.zero_le _
  | band a | spine a _ => exact a.scale
  | relay a => exact a.scale

theorem Good.input (h : Good x p) : inputList (x,p) = incoming x p := by
  simp only [inputList,incoming,inPort,start,alignment,powerKey,ite_eq_left h.scale,Frame.rest]
  rfl

theorem Good.output (h : Good x p) : outputList (x,p) = outgoing x p := by
  simp only [outputList,outgoing,outPort,finish,alignment,powerKey,ite_eq_left h.scale,Frame.rest]
  rfl

end GMP.Near.Route
