import FastLDMI.Global.Concrete.Slots

/-! # Access to the installed inverse tables -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
namespace Supplied
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {q : Room w.plan.slot}
    {L : Finset I} {μ : List X} {hs : List (Finset I)}

/-- A prefetch message reads the indicated receipt from the installed
array. These rules are the data operations counted by `invoiceTime`. -/
def left (v : Seed I X K) : Cargo I (Chit I X K) → Option I
  | (.item j _,_) => v.receipts j.a
  | _ => none

def right (v : Seed I X K) : Cargo I (Chit I X K) → Option I
  | (.item j _,_) => v.receipts j.b
  | _ => none

def first (v : Seed I X K) (z : Mail X I K) := z.tag.bind v.receipts
def second (v : Seed I X K) (z : Mail X I K) := v.receipts z.anchor

/-- Each stage, including those entering with a reduced live set,
can use its allocated arrays for all inverse-key operations. -/
structure Installed (w : Zone I X K) (q : Room w.plan.slot) (μ : List X)
    (v : Seed I X K) : Prop where
  loaded : load w q v = Station.start w q μ
  billed : install w q v = Station.installCost w q μ
  previous : left v = preA w.plan w.T
  next : right v = preB w.plan w.T
  forward : first v = postA w.plan w.T
  backward : second v = postB w.plan w.T
  listed : (tape v.desk.1.2).listed = w.publicNames
  ordinary : v.ordinary = w.T
  keys : v.book = CacheBook.start w
  desk : v.desk = prepared w μ
  inverse : v.book.2 = frozen w.plan
  invoice : v.receipts = Conveyor.invoice w.plan w.T

omit [DecidableEq K] [Fintype I] in
theorem installed (q : Room w.plan.slot) (μ : List X) :
    Installed w q μ (Seed.expected w μ) := by
  refine ⟨rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · funext ⟨p,v⟩; cases p <;> rfl
  funext ⟨p,v⟩; cases p <;> rfl

inductive Complete (w : Zone I X K) (q : Room w.plan.slot) (μ : List X) :
    Finset I → List (Finset I) → List (Seed I X K) → Prop
  | nil (L : Finset I) : Complete w q μ L [] []
  | cons {L H hs v vs} :
      Installed ((w.atLive L).slab H) q μ v →
      Complete w q μ (L \ H) hs vs →
      Complete w q μ L (H::hs) (v::vs)

omit [DecidableEq K] [Fintype I] in
theorem complete (w : Zone I X K) (q : Room w.plan.slot) (μ : List X) (L : Finset I)
    (hs : List (Finset I)) : Complete w q μ L hs (expectedLine w μ L hs) := by
  induction hs generalizing L with
  | nil => exact .nil L
  | cons H hs ih => exact .cons (installed (w:=(w.atLive L).slab H) q μ) (ih _)

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
