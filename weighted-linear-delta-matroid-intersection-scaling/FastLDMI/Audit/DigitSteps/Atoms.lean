import FastLDMI.ScalingCode

/-! # A unit-event alphabet and evaluator for the scaling atoms -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


/-- Parameters record observations for auditing. Each constructor counts
once. The alphabet has no operation to inject an arbitrary charge. -/
inductive Op where
  | copy
  | left
  | right
  | read (size address : Nat)
  | literal (n : Nat)
  | add (x y : Int)
  | sub (x y : Int)
  | mul (x y : Int)
  | half (x : Int)
  | lt (x y : Int)
  | le (x y : Int)
  | negate (b : Bool)
  | both (a b : Bool)
  | writeLeft
  | writeRight
  | pass
  | branch (b : Bool)
  | reserve (size : Nat)
  | seed (size : Nat)
  | zeroCursor
  | check (index : Nat) (live : Bool)
  | address (index : Nat)
  | store (index : Nat)
  | accumulate (index : Nat) (prior bit : Bool)
  | increment (index : Nat)
  | close
  | loopTest (b : Bool)
  deriving Repr, DecidableEq

/-- The log is a mathematical observation. The cost of a straight-line
fragment is the number of primitive operations, including control. -/
structure Local (A : Type) where
  value : A
  log : List Op

def Local.cost (z : Local A) := z.log.length

/-- Each primitive is interpreted directly on its input. The denotation
carried by the type index is never invoked here. -/
def perform {A B : Type} {f : A → B} (a : Atom f) : A → Local B :=
  match a with
  | .copy => fun x => ⟨x,[.copy]⟩
  | .left => fun x => ⟨x.1,[.left]⟩
  | .right => fun x => ⟨x.2,[.right]⟩
  | .read (m:=k) => fun x => ⟨x.1 x.2,[.read k x.2.val]⟩
  | .small n _ => fun _ => ⟨(n : Int),[.literal n]⟩
  | .plus => fun x => ⟨x.1+x.2,[.add x.1 x.2]⟩
  | .minus => fun x => ⟨x.1-x.2,[.sub x.1 x.2]⟩
  | .times => fun x => ⟨x.1*x.2,[.mul x.1 x.2]⟩
  | .half => fun x => ⟨x/2,[.half x]⟩
  | .lt => fun x => ⟨decide (x.1 < x.2),[.lt x.1 x.2]⟩
  | .le => fun x => ⟨decide (x.1 ≤ x.2),[.le x.1 x.2]⟩
  | .not => fun x => ⟨!x,[.negate x]⟩
  | .and => fun x => ⟨x.1 && x.2,[.both x.1 x.2]⟩

theorem perform_spec {f : A → B} (a : Atom f) (x : A) :
    (perform a x).value = f x ∧ (perform a x).cost = 1 := by
  cases a <;> exact ⟨rfl,rfl⟩

end FastLDMI.Scaling.DigitSteps
