import FastLDMI.Blocking.Pipe.Scalar.ReserveBound

/-! Each purchased query enters the next batch exactly once. The final sweep exits without buying. The zero-fuel case is unreachable for the prescribed budget. -/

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

variable {choice other : Option (Fin n)} {offer : Bid n}

variable {α₀ α₁ : Sweep n}

variable {β₀ β₁ β₂ : Plan n}

def trial (A : Readout n I K) (F U : Finset (Fin n)) (m : ℕ) (d : Plan n) :
    Result (Sweep n) :=
  let r := eraseMany F d.D
  let t := eraseMany U d.D
  let y := sweep A r.value t.value m d.b d.h
  ⟨y.value,fields 3+2*callWith 2+r.cost+t.cost+callWith 6+y.cost+produce 1⟩

def promote (d : Plan n) (a : Sweep n) (i : Fin n) : Result (Plan n) :=
  let h := refund a.links d.h a.spent a.out
  ⟨after d a i h.value,fields 6+callWith 4+h.cost+store1+produce 3⟩

def buy (A : Readout n I K) (F U : Finset (Fin n)) (m : ℕ) :
    ℕ → Plan n → Result (Finset (Fin n))
  | 0,d => ⟨d.D,test1+fetch1+produce 1⟩
  | k+1,d =>
    let a := trial A F U m d
    let w := test1+arith1+callWith 5+a.cost+fetch1+test1
    match a.value.pick with
    | none => ⟨d.D,w+fetch1+produce 1⟩
    | some i =>
      let v := promote d a.value i
      let t := buy A F U m k v.value
      ⟨t.value,w+callWith 3+v.cost+callWith 6+t.cost+produce 1⟩

theorem trial_ok (v : Tentative A F U p C β₀) :
    Finished A F U m β₀ (trial A F U m β₀).value := by
  simp only [trial,erase_eq]
  exact sweep_ok v.below

theorem promoted (v : Tentative A F U p C β₀) (a : Finished A F U m β₀ α₀)
    (g : α₀.pick = some u) : Tentative A F U p C (promote β₀ α₀ u).value ∧
    Funded α₀.links β₀.h α₀.spent (promote β₀ α₀ u).value.h := by
  have x := refund_ok a.balanced (a.earlier v.below)
  exact ⟨v.after a g x.1,x⟩

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
