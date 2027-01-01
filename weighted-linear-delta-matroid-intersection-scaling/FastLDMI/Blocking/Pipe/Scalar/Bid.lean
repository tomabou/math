import FastLDMI.Blocking.Pipe.Scalar.SeekPrice

/-! A bid records a tentative predecessor and the credit sent to it. The first exhausted root with enough cash may buy one query. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

structure Bid (n : ℕ) where
  pos : ℕ
  dest : Option (Fin n)
  out : ℕ
  spent : ℕ
  pick : Option (Fin n)

def toll (n m : ℕ) (u : Fin n) (pick : Option (Fin n)) :=
  if pick = some u then m*n else 0

def claim (u : Fin n) (m c : ℕ) (pick : Option (Fin n)) (a : Find n) :
    Result (Bid n) :=
  let base := fields 3+3*test1+arith1
  if pick = none ∧ a.pos = 0 ∧ m*n ≤ a.left then
    let out := a.left-m*n
    ⟨⟨a.pos,a.dest,out,c-out,some u⟩,base+2*arith1+produce 5⟩
  else ⟨⟨a.pos,a.dest,a.left,c-a.left,pick⟩,base+arith1+produce 5⟩

def bid (A : Readout n I K) (F U : Finset (Fin n)) (u : Fin n) (m k c : ℕ)
    (pick : Option (Fin n)) : Result (Bid n) :=
  if u ∈ U then
    let a := seek A F u m k c
    let t := claim u m c pick a.value
    ⟨t.value,fetch1+test1+callWith 6+a.cost+callWith 5+t.cost+produce 5⟩
  else ⟨⟨k,none,c,0,pick⟩,fetch1+test1+produce 5⟩

structure Mail (A : Readout n I K) (F U : Finset (Fin n)) (u : Fin n) (m k pos : ℕ)
    (dest : Option (Fin n)) (out spent : ℕ) (pick : Option (Fin n)) : Prop where
  lower : pos ≤ k
  covers : ∀ i, A.yes F u i → i.val < k → i.val < pos
  points : ∀ i, dest = some i → A.yes F u i ∧ pos = i.val + 1
  still : u ∉ U → pos = k ∧ dest = none
  admits : pick = some u → u ∈ U ∧ pos = 0
  halt : pick = none → u ∈ U → dest = none → out < m ∨ pos = 0 ∧ out < m*n
  price : spent = m*(k-pos) + toll n m u pick

def Receipt (A : Readout n I K) (F U : Finset (Fin n)) (u : Fin n) (m k c : ℕ)
    (pick : Option (Fin n)) (t : Bid n) :=
  Mail A F U u m k t.pos t.dest t.out t.spent t.pick ∧
  c = t.spent + t.out ∧ (t.pick = pick ∨ t.pick = some u ∧ pick = none)

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
