import FastLDMI.BranchCosts.Transfer

/-! Substitution in the complete refund pass, successful promotion and all purchase trials. -/

namespace FastLDMI.BranchCosts
open LDMI Steps Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Activation

open Control
noncomputable section
variable {n : ℕ}

def pay (l : Links n) (h p f : CursorMap n) (r : Refund n) (i : Fin n) : MM.Result (Refund n) :=
  let a := move l h p f r i
  ⟨a.value,a.events.length⟩

theorem pay_eq (l : Links n) (h p f : CursorMap n) (r : Refund n) (i : Fin n) :
    pay l h p f r i = transfer l h p f r i := by
  obtain ⟨a,b⟩ := move_exact l h p f r i
  simp only [pay,a,b]

def fund (l : Links n) (h p f : CursorMap n) : MM.Result (CursorMap n) :=
  let x := alloc n 0
  let y := alloc n 0
  let z := alloc n 0
  let r := Refund.mk x.value y.value z.value
  let order := lane n true
  let t := stride (fun i v => pay l h p f v i) order.value r
  ⟨t.value.left,3*callWith 2+x.cost+y.cost+z.cost+produce 3+callWith 2+order.cost+
    callWith 3+t.cost+fetch1+produce 1⟩

theorem fund_eq (l : Links n) (h p f : CursorMap n) : fund l h p f = refund l h p f := by
  simp only [fund,refund,pay_eq]

def advance (d : Plan n) (a : Sweep n) (i : Fin n) : MM.Result (Plan n) :=
  let t := fund a.links d.h a.spent a.out
  ⟨after d a i t.value,fields 6+callWith 4+t.cost+store1+produce 3⟩

theorem advance_eq (d : Plan n) (a : Sweep n) (i : Fin n) :
    advance d a i = promote d a i := by
  simp only [advance,promote,fund_eq]

variable {I K : Type} [Field K] [DecidableEq K]

def purchase (A : Readout n I K) (F U : Finset (Fin n)) (m : ℕ) :
    ℕ → Plan n → MM.Result (Finset (Fin n))
  | 0,d => ⟨d.D,test1+fetch1+produce 1⟩
  | k+1,d =>
    let a := trial A F U m d
    let w := test1+arith1+callWith 5+a.cost+fetch1+test1
    match a.value.pick with
    | none => ⟨d.D,w+fetch1+produce 1⟩
    | some i =>
      let v := advance d a.value i
      let t := purchase A F U m k v.value
      ⟨t.value,w+callWith 3+v.cost+callWith 6+t.cost+produce 1⟩

theorem purchase_eq (A : Readout n I K) (F U : Finset (Fin n)) (m k : ℕ) (d : Plan n) :
    purchase A F U m k d = buy A F U m k d := by
  induction k generalizing d with
  | zero => rw [purchase,buy]
  | succ k ih =>
    rw [purchase,buy]
    cases (trial A F U m d).value.pick <;> simp only [advance_eq,ih]

end
end FastLDMI.BranchCosts
