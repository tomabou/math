import FastLDMI.Blocking.Pipe.Scalar.CloseStitch

/-! Polish syntax for the DFS replay. A leaf consumes exactly one child reply. Successful subtrees have no right sibling in the stream. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor
omit [Fintype I]

variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {right left : Face I X K}

variable {F₀ F₁ : Finset I}

variable {tk : Chit I X K} {cgs cgs₁ cgs₂ : List (Cargo I (Chit I X K))}
    {ep : Pulse I (Mail X I K)} {get : Chit I X K → Cursor I X K}
    {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

namespace Scalar
variable [Fintype X] {w : Zone I X K}
variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {events : List (StageEvent I (Chit I X K) (Mail X I K) (Cursor I X K))}
    {word₀ word₁ word₂ : List (Mail X I K)}
inductive PathLog (I X K : Type)
  | leaf (e : X) (r : Reply I K)
  | cut (e : X) (i : I) (a : X) (child : PathLog I X K)
  | resume (e : X) (i : I) (a : X) (child next : PathLog I X K)

namespace PathLog

def strokes : PathLog I X K → List (Stroke I X K)
  | .leaf e _ => [.descend e none]
  | .cut e i a d => .descend e (some (i,a)) :: d.strokes
  | .resume e i a d n => .descend e (some (i,a)) :: (d.strokes ++ n.strokes)

def answers : PathLog I X K → List (Reply I K)
  | .leaf _ r => [r]
  | .cut _ _ _ d => d.answers
  | .resume _ _ _ d n => d.answers ++ n.answers

def won : PathLog I X K → Bool
  | .leaf _ r => wins r
  | .cut .. => true
  | .resume _ _ _ _ n => n.won

def valid : PathLog I X K → Prop
  | .leaf .. => True
  | .cut _ _ _ d => d.valid ∧ d.won = true
  | .resume _ _ _ d n => d.valid ∧ d.won = false ∧ n.valid

abbrev Outcome (I X K : Type) := Memo X I K × Option (Plan I K)

def attach (a b e : X) (v : Outcome I X K) : Outcome I X K :=
  match v.2 with
  | none => (v.1.link a b (v.1.hold e),none)
  | some _ => v

def rise (L : Finset I) (ord : I → X) (i : I) (v : Outcome I X K) : Outcome I X K :=
  (v.1,v.2.map (fun p => .add i (.put (v.1.hold (ord i)) L (v.1.val (ord i)) p)))

def eval (L : Finset I) (ord : I → X) : PathLog I X K → Memo X I K → Outcome I X K
  | .leaf e r,b => (commit b e r,planOf r)
  | .cut _ i _ d,b => rise L ord i (d.eval L ord b)
  | .resume e _ a d n,b =>
    let t := d.eval L ord b
    n.eval L ord (t.1.link a e (t.1.hold e))

theorem shape (v : PathLog I X K) (h : v.valid) (ord : I → X) (b : Memo X I K) :
    (v.eval L ord b).2.isSome = v.won := by
  induction v generalizing b with
  | leaf _ r => cases r <;> rfl
  | cut _ _ _ d ih => simpa [eval,rise,won] using (ih h.1 b).trans h.2
  | resume _ _ _ d n ih jh => exact jh h.2.2 _

end PathLog

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
