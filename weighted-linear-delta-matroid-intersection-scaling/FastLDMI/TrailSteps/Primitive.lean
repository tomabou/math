import FastLDMI.Execution.Steps.Events
import FastLDMI.Arms.TJ.Cull.Score

/-! Fixed operations for a single pass over the recovery trail. Sequencing concatenates observations, never inspects them. -/

namespace FastLDMI.TrailSteps
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps
noncomputable section

variable {I K : Type}

variable {A B : Type}

/-- A bind is notation for concatenating two straight-line blocks. The
code explicitly loads and saves operands, including at recursive calls. -/
scoped instance : Monad Evaluation where
  pure x := ⟨x,[]⟩
  bind p k :=
    let q := k p.value
    ⟨q.value,p.events ++ q.events⟩

theorem bind_value (p : Evaluation A) (f : A → Evaluation B) :
    (p >>= f).value = (f p.value).value := rfl
theorem bind_events (p : Evaluation A) (f : A → Evaluation B) :
    (p >>= f).events = p.events ++ (f p.value).events := rfl
theorem pure_value (a : A) : (pure a : Evaluation A).value = a := rfl
theorem pure_events (a : A) : (pure a : Evaluation A).events = [] := rfl

def load (x : A) : Evaluation A := ⟨x,[.load]⟩
def save (x : A) : Evaluation A := ⟨x,[.store]⟩
def testBit (x : Bool) : Evaluation Bool := ⟨x,[.branch]⟩
def dispatch : Evaluation Unit := ⟨(),[.tag,.branch]⟩
def jump : Evaluation Unit := ⟨(),[.jump]⟩
def choose (c : Bool) (x y : A) : Evaluation A := ⟨if c then x else y,[.branch]⟩
def disj (x y : Bool) : Evaluation Bool := ⟨x || y,[.arithmetic]⟩
def conj (x y : Bool) : Evaluation Bool := ⟨x && y,[.arithmetic]⟩
def invert (x : Bool) : Evaluation Bool := ⟨!x,[.arithmetic]⟩
def member [DecidableEq I] (U : Finset I) (i : I) : Evaluation Bool :=
  ⟨decide (i ∈ U),[.fetch]⟩
def push (x : Bool) (s : List Bool) : Evaluation (List Bool) := do
  let h ← save x
  let t ← save s
  pure (h::t)

variable [Field K]
def nilK : Evaluation K := ⟨0,[.literal]⟩
def unitK : Evaluation K := ⟨1,[.literal]⟩
def plus (x y : K) : Evaluation K := ⟨x+y,[.field]⟩
def minus (x y : K) : Evaluation K := ⟨x-y,[.field]⟩
def times (x y : K) : Evaluation K := ⟨x*y,[.field]⟩
def zeroTest (z : K → Bool) (x : K) : Evaluation Bool := ⟨z x,[.zero]⟩
def quotient (x y : K) (_ : y ≠ 0) : Evaluation K := ⟨x/y,[.divide]⟩

def styleBit (w : Style K) : Evaluation Bool :=
  ⟨match w with | .pair => false | .temp _ => true,[.tag]⟩
def coefficient : Style K → Evaluation K
  | .pair => nilK
  | .temp a => load a

def emitPlane (d : Bool) (x y : K) : Evaluation (Plane K) := do
  let l ← save d
  let m ← save x
  let r ← save y
  pure ⟨l,m,r⟩

def emitFlags (b : List Bool) (x y : K) (d : Bool) : Evaluation (Trail.Flags K) := do
  let h ← save b
  let l ← save x
  let r ← save y
  let k ← save d
  jump
  pure ⟨h,l,r,k⟩

end
end FastLDMI.TrailSteps
