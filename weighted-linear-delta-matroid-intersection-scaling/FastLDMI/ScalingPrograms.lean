import FastLDMI.ScalingDigits
import FastLDMI.ScalingCode

/-!
# Pseudocode for the scaling pass

1. Count binary places in the size bound by doubling, then tabulate the
   amplified input and set the mark scale.
2. Double the common place until every scaled coordinate has a sign prefix.
3. Initialize the digit solver. Repeatedly halve the common place, refine all
   prefixes, and call the solver with the resulting incoming prices.

The size counter, place and residuals are ordinary integers. The algorithm
does not evaluate a logarithm, exponent, whole-table comparison or bit slice
as a scalar instruction.
-/

namespace FastLDMI.Scaling

namespace Code

variable {A B C : Type} {m : Nat}

def src (A : Type) : Code (@id A) := .atom .copy

def l {f : A → B × C} (p : Code f) : Code (fun x => (f x).1) :=
  .seq p (.atom .left)

def r {f : A → B × C} (p : Code f) : Code (fun x => (f x).2) :=
  .seq p (.atom .right)

def num (n : Nat) (h : n ≤ 256 := by decide) : Code (fun _ : A => (n : Int)) :=
  .atom (.small n h)

def add {f g : A → Int} (p : Code f) (q : Code g) : Code (fun x => f x + g x) :=
  .seq (.pair p q) (.atom .plus)

def sub {f g : A → Int} (p : Code f) (q : Code g) : Code (fun x => f x - g x) :=
  .seq (.pair p q) (.atom .minus)

def mul {f g : A → Int} (p : Code f) (q : Code g) : Code (fun x => f x * g x) :=
  .seq (.pair p q) (.atom .times)

def less {f g : A → Int} (p : Code f) (q : Code g) :
    Code (fun x => decide (f x < g x)) :=
  .seq (.pair p q) (.atom .lt)

def le {f g : A → Int} (p : Code f) (q : Code g) :
    Code (fun x => decide (f x ≤ g x)) :=
  .seq (.pair p q) (.atom .le)

def fetch {f : A → Fin m → B} {i : A → Fin m} (p : Code f) (q : Code i) :
    Code (fun x => f x (i x)) :=
  .seq (.pair p q) (.atom .read)

def sign {f g : A → Int} (a : Code f) (d : Code g) :
    Code (fun x => signDigit (f x) (g x)) :=
  Code.cond (a.less (.num 0))
    (.pair ((Code.num 0).sub (.num 1)) (a.add d)) (.pair (.num 0) a)

def finer {f : A → Int} {g : A → Digit} (d : Code f) (p : Code g) :
    Code (fun x => refineDigit (f x) (g x)) :=
  Code.cond (p.r.less d)
    (.pair (p.l.add p.l) p.r) (.pair ((p.l.add p.l).add (.num 1)) (p.r.sub d))

end Code

namespace Driver

open Code

variable {X S : Type} {m : Nat}

abbrev Count := Int × Int × Int
abbrev Scaled (X : Type) (m : Nat) := (X × Int) × (Fin m → Int)
abbrev Measure (m : Nat) := (Fin m → Int) × Int
abbrev Pending (X : Type) (m : Nat) := (X × Int) × Int × (Fin m → Digit)
abbrev Stage (X S : Type) (m : Nat) := Pending X m × S

/-- The source is a triple `(environment, size, costs)`. -/
def startCount (u : Arg X m) : Count := (u.2.1, 1, 0)
def counting (u : Count) := decide (u.2.1 ≤ u.1)
def advanceCount (u : Count) : Count := (u.1, u.2.1 + u.2.1, u.2.2 + 1)

def startCountCode (X : Type) (m : Nat) : Code (@startCount X m) :=
  .pair (src _).r.l (.pair (.num 1) (.num 0))

def countingCode : Code counting := (src Count).r.l.le (src Count).l

def advanceCountCode : Code advanceCount :=
  let u := src Count
  .pair u.l (.pair (u.r.l.add u.r.l) (u.r.r.add (.num 1)))

def prepare (u : Arg X m × Count) : Scaled X m :=
  let j := 256 * u.2.2.2
  let l := 2 * j + 2
  let a := 10 * u.1.2.1 * (l + j + 1)
  ((u.1.1, l), fun i => a * u.1.2.2 i)

def prepareCode (X : Type) (m : Nat) : Code (@prepare X m) :=
  let u := src (Arg X m × Count)
  let v := src ((Arg X m × Count) × Int)
  let w := src (((Arg X m × Count) × Int) × Int)
  let z := src ((((Arg X m × Count) × Int) × Int) × Int)
  let e := src (((((Arg X m × Count) × Int) × Int) × Int) × Fin m)
  .bind ((num 256).mul u.r.r.r) <|
    .bind (((num 2).mul v.r).add (num 2)) <|
      .bind (((num 10).mul w.l.l.l.r.l).mul ((w.r.add w.l.r).add (num 1))) <|
        .pair (.pair z.l.l.l.l.l z.l.r)
          (.table m (e.l.r.mul (e.l.l.l.l.l.r.r.fetch e.r)))

def startMeasure (u : Scaled X m) : Measure m := (u.2, 1)
def measuring (u : Measure m) : Bool :=
  !(scanAnd fun i => decide (0 - u.2 ≤ u.1 i) && decide (u.1 i < u.2))
def advanceMeasure (u : Measure m) : Measure m := (u.1, u.2 + u.2)

def startMeasureCode (X : Type) (m : Nat) : Code (@startMeasure X m) :=
  .pair (src _).r (.num 1)

def measuringCode (m : Nat) : Code (@measuring m) :=
  let e := src (Measure m × Fin m)
  let x := e.l.l.fetch e.r
  let d := e.l.r
  let c := Code.all m (.seq (.pair (((num 0).sub d).le x) (x.less d)) (.atom .and))
  c.seq (.atom .not)

def advanceMeasureCode (m : Nat) : Code (@advanceMeasure m) :=
  let u := src (Measure m)
  .pair u.l (u.r.add u.r)

def initialTable (u : Scaled X m × Measure m) : Pending X m :=
  (u.1.1, u.2.2, fun i => signDigit (u.1.2 i) u.2.2)

def initialTableCode (X : Type) (m : Nat) : Code (@initialTable X m) :=
  let u := src (Scaled X m × Measure m)
  let e := src ((Scaled X m × Measure m) × Fin m)
  .pair u.l.l (.pair u.r.r (.table m ((e.l.l.r.fetch e.r).sign e.l.r.r)))

def argument (p : Pending X m) : Arg X m :=
  (p.1.1, p.1.2, fun i => price (p.2.2 i).1 p.1.2)

def argumentCode (X : Type) (m : Nat) : Code (@argument X m) :=
  let u := src (Pending X m)
  let e := src (Pending X m × Fin m)
  .pair u.l.l (.pair u.l.r (.table m ((num 4).mul ((e.l.r.r.fetch e.r).l.sub e.l.l.r))))

def refining (u : Stage X S m) : Bool := decide (1 < u.1.2.1)

def refiningCode (X S : Type) (m : Nat) : Code (@refining X S m) :=
  (num 1).less (src (Stage X S m)).l.r.l

def advanceStage (u : Stage X S m) : Stage X S m :=
  let d := u.1.2.1 / 2
  ((u.1.1, d, fun i => refineDigit d (u.1.2.2 i)), u.2)

def advanceStageCode (X S : Type) (m : Nat) : Code (@advanceStage X S m) :=
  let u := src (Stage X S m)
  let v := src (Stage X S m × Int)
  let e := src ((Stage X S m × Int) × Fin m)
  .bind (.seq u.l.r.l (.atom .half)) <|
    .pair (.pair v.l.l.l (.pair v.r (.table m (e.l.r.finer (e.l.l.l.r.r.fetch e.r))))) v.l.r

def nextArg (u : Stage X S m) : Arg X m × S := (argument u.1, u.2)

def nextArgCode (X S : Type) (m : Nat) : Code (@nextArg X S m) :=
  .pair (.seq (.atom .left) (argumentCode X m)) (.atom .right)

def forget (u : Stage X S m × S) : Stage X S m := (u.1.1, u.2)

def forgetCode (X S : Type) (m : Nat) : Code (@forget X S m) :=
  .pair (src _).l.l (.atom .right)

def finishCode (X S : Type) (m : Nat) : Code (@Prod.snd (Pending X m) S) :=
  .atom .right

end Driver
end FastLDMI.Scaling
