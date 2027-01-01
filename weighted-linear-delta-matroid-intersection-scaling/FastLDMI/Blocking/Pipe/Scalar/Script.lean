import FastLDMI.Blocking.Pipe.Scalar.Controller

/-! A closed program for the actual stack. Width bounds are checked at construction, while all ticks keep their own exact dynamic times. -/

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

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

inductive Receipt (I K D : Type) : Type → Type 1
  | ordinary {Q} : Receipt I K D Q
  | pair : Receipt I K D (Bid D I K)

inductive Script {I : Type} (X K D : Type) [LinearOrder I] [LinearOrder X]
    [Fintype I] [Fintype X] [Field K] [DecidableEq K] (W : ℕ) :
    {P R : Type} → Tower I P R → Type 1
  | finish : Script X K D W (.endpt (I:=I))
  | layer {P Q R J : Type} {p : Driver I P Q R} {v : Tower I Q J} {w : Zone I X K} :
      w.size ≤ W → Receipt I K D Q → Controller w p → Script X K D W v → Script X K D W (.layer p v)

def instruction (c : Compiled w n p) (h : n ≤ 59000) (g : w.size ≤ W)
    (d : Script X K D W v) : Script X K D W (.layer p v) :=
  .layer g .ordinary (.regular c h) d

def scriptSegment (w : Zone I X K) (h : w.size ≤ W) (μ : List X)
    (lower : Assembly I (Mail X I K)) (d : Script X K D W lower.stack) :
    Script X K D W (segment w μ lower).stack :=
  let e := instruction (releaseCode w) (by decide) h d
  let v := instruction (relay w (leftFee w)) (by decide) h e
  let q := Script.layer h .ordinary .credit v
  let p := instruction (relay w (secondFee w)) (by decide) h q
  let t := instruction (relay w (firstFee w)) (by decide) h p
  let u := instruction (requestCode w) (by decide) h t
  instruction (unpackCode w) (by decide) h u

def scriptLine (w : Zone I X K) (μ : List X) :
    (L : Finset I) → (hs : List (Finset I)) → Script X K D w.size (line w μ L hs).stack
  | _,[] => instruction (endCode w) (by decide) le_rfl .finish
  | L,H::hs => scriptSegment ((w.atLive L).slab H) le_rfl μ (line w μ (L \ H) hs)
      (scriptLine w μ (L \ H) hs)

def stackCode (w : Zone I X K) (μ : List X) (hs : List (Finset I)) (D : Type) :
    Script X K D w.size (conveyor w μ hs D).stack :=
  .layer (w:=w) le_rfl .pair (.regular (terminalCode w D) (by decide))
    (instruction (openCode w D) (by decide) le_rfl (scriptLine w μ w.live hs))

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
