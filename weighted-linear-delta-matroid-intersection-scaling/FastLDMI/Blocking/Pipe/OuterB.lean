import FastLDMI.Blocking.Pipe.InnerB

/-! The two children share only the frozen palette and a stack entry. The second child uses the first subtree's split list, with no need for its actual failure mask. -/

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

def bottomB (L : Finset I) (c : Machine I X) (q : TaskB I X K) (s : ActiveTape X I K) :
    Cursor I X K :=
  match q.face with
  | .root j => orientB c q s j.a j.b
  | .inner l a =>
    if spot c.row L l.screen = none then .confirm q s ∅
    else
      let e := s.spare.headD a
      orientB c q (s.write e s.spare.tail l.screen false) e (c.ord l.j)

def loanB (A : I → I → K) (s : ActiveTape X I K) (l : Lane I K) (a : X)
    (k : I) : Option (X × X) :=
  if A l.j k = 0 then none else some (s.spare.headD a,a)

def repay (s : ActiveTape X I K) : Option (X × X) → ActiveTape X I K
  | none => s
  | some (a,b) => tie s a b

def weight (A : I → I → K) (k : I) : Face I X K → K
  | .root j => if j.y k = 0 then 0 else j.x k
  | .inner l _ => if A l.j k = 0 then 0 else l.screen k

def branchB (A : I → I → K) (T : Finset I) (c : Machine I X)
    (q : TaskB I X K) (s : ActiveTape X I K) (k : I) : Cursor I X K :=
  match q.face with
  | .root j =>
    let e := s.spare.headD j.a
    let b := if j.y k = 0 then j.b else j.a
    .start ⟨q.φ,.inner (Lane.start T q.φ j.x j.y k) e,
      .first q.face k (some (e,b)) q.tail⟩
      (s.write e s.spare.tail (Lane.residue j.x j.y k) false)
  | .inner l a =>
    let j : Job I X K := ⟨l,a,∅,∅,.leaf⟩
    .start ⟨q.φ,Face.job (j.first A T c q.φ q.φ s k .leaf),
      .first q.face k (loanB A s l a k) q.tail⟩ (j.load A s k)

def childB (A : I → I → K) (T : Finset I) (c : Machine I X)
    (φ : I → I) (k : I) (U : Finset I) : Face I X K → Face I X K
  | .root j =>
    let M := (Lane.start T φ j.x j.y k).Seats ∪ cluster T φ U
    .inner (Lane.follow M j.x j.y k) (if j.y k = 0 then j.a else j.b)
  | .inner l a =>
    let M := (Lane.first T φ A l k).Seats ∪ cluster T φ U
    .inner (Lane.second A l k M) (if A l.j k = 0 then a else c.ord l.j)

def afterB (A : I → I → K) (T : Finset I) (c : Machine I X)
    (φ : I → I) (s : ActiveTape X I K) (V : Finset I) : TrailB I X K → Cursor I X K
  | .stop => .idle (over T φ V) s
  | .first f k u h => .start ⟨φ,childB A T c φ k V f,.second f k u V h⟩ s
  | .second f k u U h => .confirm ⟨φ,f,h⟩ (repay s u) (insert k (U ∪ V))

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
