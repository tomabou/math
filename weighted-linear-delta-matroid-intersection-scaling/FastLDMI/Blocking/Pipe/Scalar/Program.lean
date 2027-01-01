import FastLDMI.Blocking.Pipe.Scalar.BlockCode

/-! Typed instructions for the stage kernels. Each constructor determines its result function. The natural index is a static linear upper bound, distinct from dynamic time. -/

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

inductive Program (w : Zone I X K) : {P Q : Type} → ℕ → (P → Q) → Type 1 where
  | micro {P Q n m} {f : P → Q} :
      Micro.Code K m f → m ≤ n*w.size → Program w n f
  | access {P Q n} {f : P → Q} : View w n f → Program w n f
  | make {P Q n} {f : P → Q} : FrameOp w n f → Program w n f
  | expose {P Q} {f : P → Q} : MatchOp w f → Program w 40 f
  | diagonal : Program w 127 w.diag
  | closure : Program w 133
      (fun x : (I → I) × Finset I => cluster w.T x.1 x.2)
  | pair {P Q R m n} {f : P → Q} {g : P → R} :
      Program w m f → Program w n g → Program w (m+n+2) (fun x => (f x,g x))
  | seq {P Q R m n} {f : P → Q} {g : Q → R} :
      Program w m f → Program w n g → Program w (m+n+1) (fun x => g (f x))
  | bind {P Q R m n} {f : P → Q} {g : P × Q → R} :
      Program w m f → Program w n g → Program w (m+n+3) (fun x => g (x,f x))
  | branch {P Q n m t} {p : P → Bool} {f g : P → Q} :
      Program w t p → Program w n f → Program w m g →
      Program w (t+1+n+m) (fun x => if p x then f x else g x)
  | opt {P Q R n m t} {p : P → Option R} {f : P → Q} {g : P × R → Q} :
      Program w t p → Program w n f → Program w m g →
      Program w (t+3+n+m) (fun x => match p x with | none => f x | some y => g (x,y))
  | cases {P Q R J n m t} {p : P → R ⊕ J} {f : P × R → Q} {g : P × J → Q} :
      Program w t p → Program w n f → Program w m g →
      Program w (t+3+n+m) (fun x => Sum.elim (fun y => f (x,y)) (fun y => g (x,y)) (p x))
  | cap {P Q n m} {f : P → Q} : Program w n f → n ≤ m → Program w m f

namespace Program

def time {P Q n} {f : P → Q} (p : Program w n f) (x : P) : ℕ :=
  match p with
  | .micro q _ => q.time x
  | .access (n:=j) _ => j
  | .make (n:=j) _ => j
  | .expose q => q.time x
  | .diagonal => (w.backend.gather w.dia w.H x).cost
  | .closure => 3 + (collect K w.plan.row w.T x.1 x.2).cost
  | .pair a b => a.time x + b.time x + 2
  | .seq (f:=g) a b => a.time x + b.time (g x) + 1
  | .bind (f:=g) a b => a.time x + b.time (x,g x) + 3
  | .branch (p:=q) a b r => a.time x + 1 + if q x then b.time x else r.time x
  | .opt (p:=q) a b r => a.time x + 3 + match q x with
    | none => b.time x
    | some y => r.time (x,y)
  | .cases (p:=q) a b r => a.time x + 3 +
    Sum.elim (fun y => b.time (x,y)) (fun y => r.time (x,y)) (q x)
  | .cap a _ => a.time x

def run (p : Program w n f) (x : P) := MM.Result.mk (f x) (p.time x)

@[simp] theorem value (p : Program w n f) (x : P) : (p.run x).value = f x := rfl

def asFunction {g : P → Q} (p : Program w n f) (h : ∀ x, f x = g x) :
    Program w n g := (funext h : f = g) ▸ p

end Program

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
