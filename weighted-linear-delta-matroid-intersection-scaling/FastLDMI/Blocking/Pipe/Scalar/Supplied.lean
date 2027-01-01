import FastLDMI.Blocking.Pipe.Scalar.InstallColumns

/-! A service call is run synchronously at a send boundary. The two child ledgers describe the downstream run and any resumed producer. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : Processor} {d : Curve.Sizes}

structure Service (n : ℕ) (V W K : Type) where
  buffer : Buffer V W K
  aperture : Aperture n V W
  seed : Processor
  base : ℕ
  batch : ℕ

namespace Service
variable (z : Service n V W K)

def value [Field K] := matrix z.buffer z.aperture

def supply [Field K] (q : Request (Fin n) D) (y : Table n K) :=
  issue z.seed z.base z.batch z.buffer z.aperture q y

def run [Field K] : Ledger (Fin n) D → Table n K → Result (Table n K)
  | .done,y => ⟨y,test1+produce 1⟩
  | .send q l r,y =>
    let a := z.supply q y
    let b := run l a.value
    let c := run r b.value
    ⟨c.value,readNode 3+fields 5+3*callWith 3+a.cost+b.cost+c.cost+produce 1⟩

structure Valid (p : ℕ) : Prop where
  pos : 0 < z.batch
  pay : z.batch ≤ p
  ready : ∀ {D : Type} (q : Request (Fin n) D) (y : Table n K),
    (z.supply q y).value = (install q.columns (q.columns.map z.value) y).value
  cost : ∀ {D : Type} (q : Request (Fin n) D) (y : Table n K),
    ((z.supply q y).cost+100)*z.batch ≤ 226000*p*(q.size+z.batch)

variable {z}

theorem serves (v : Valid z t) {l : Ledger (Fin n) D} {y : Table n K} {A B : Finset (Fin n)}
    (e : Ledger.Fresh A l B) (p : stores z.value y A) :
    stores z.value (z.run l y).value B := by
  induction e generalizing y with
  | done => exact p
  | send _ _ _ _ ih jh =>
    simp only [run,v.ready]
    exact jh (ih (install_stores p _))

theorem cost (v : Valid z t) (l : Ledger (Fin n) D) (y : Table n K) :
    (z.run l y).cost*z.batch ≤ 226000*t*(l.size+l.count*z.batch) + 5*z.batch := by
  induction l generalizing y with
  | done => simp only [run,Ledger.size,Ledger.count];scalar_charges
  | send q l r ih jh =>
    have a := v.cost q y
    have b := ih (z.supply q y).value
    have c := jh (z.run l (z.supply q y).value).value
    simp only [run,Ledger.size,Ledger.count,Nat.add_mul,Nat.mul_add,one_mul] at a b c ⊢
    scalar_charges

end Service

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
