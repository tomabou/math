import FastLDMI.Blocking.Pipe.Scalar.PathParse

/-! The flat reduction maintains all mask changes. The optional loaded column comes from the certified cursor calculation. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {p q : PathLog I X K} {mem : Memo X I K}
    {ord : I → X} {r r' : Reply I K} {π : Plan I K}
def PathLog.submit (L : Finset I) (ord : I → X) (a e : X) (d : PathLog I X K)
    (b : Memo X I K) :=
  PathLog.attach a e e (d.eval L ord b)

def PathLog.relay (L : Finset I) (ord : I → X) (a b i j : X) (d : PathLog I X K)
    (u : Memo X I K) : PathLog.Outcome I X K :=
  let y := d.submit L ord i j u
  (y.1,wrap y.1 L b (y.1.val b) (wrap y.1 L a (y.1.val a) y.2))

inductive FlatLog (I X K : Type)
  | stop (a b : X)
  | lift (a b e : X) (x : I → K) (zero : Bool) (d : PathLog I X K)

namespace FlatLog
def strokes : FlatLog I X K → List (Stroke I X K)
  | .stop a b => [.flat a b none]
  | .lift a b e x z d => .flat a b (some (e,x,z)) :: d.strokes

def answers : FlatLog I X K → List (Reply I K)
  | .stop .. => []
  | .lift _ _ _ _ _ d => d.answers

def valid : FlatLog I X K → Prop
  | .stop .. => True
  | .lift _ _ _ _ _ d => d.valid

def won : FlatLog I X K → Bool
  | .stop .. => false
  | .lift _ _ _ _ _ d => d.won

def loaded (v : Memo X I K) (b e : X) (x : I → K) (z : Bool) :=
  let t := v.add e x
  if z then t.link e b ∅ else t

def eval (L : Finset I) (ord : I → X) : FlatLog I X K → Memo X I K → PathLog.Outcome I X K
  | .stop a b,v => (v.link a b ∅,none)
  | .lift a b e x z d,v => PathLog.attach a b e (d.submit L ord a e (loaded v b e x z))

theorem parse {p q : FlatLog I X K} (h : p.valid) (g : q.valid)
    (e : p.strokes ++ st₁ = q.strokes ++ st₂)
    (f : p.answers ++ out₁ = q.answers ++ out₂) :
    p = q ∧ st₁ = st₂ ∧ out₁ = out₂ := by
  cases p <;> cases q <;> simp [strokes,answers] at e f ⊢
  · tauto
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,w⟩ := e
  obtain ⟨rfl,u,v⟩ := PathLog.parse h g w f
  exact by simp [u,v]
end FlatLog

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
