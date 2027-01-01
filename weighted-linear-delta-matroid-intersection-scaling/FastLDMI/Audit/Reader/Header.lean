import FastLDMI.Audit.Reader.Instructions

/-! The once-per-reader scalar preamble. All four dimensions come from
the input. A stored number or pointer can be reused without recomputing
its defining expression. The header is also shared by the two rooms.
The sequencing operations splice static straight-line text. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift.Wrapper
open Lite Wire.Tagged

set_option synthInstance.maxSize 2600

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}
    {v : Face d D K} {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side}
    {s : Numeric.Service d.capacity V W K} {n : ℕ}

universe u

structure Straight (A : Type u) where
  val : A
  text : Code

instance : Monad Straight where
  pure a := ⟨a,[]⟩
  bind a f :=
    let b := f a.val
    ⟨b.val,a.text ++ b.text⟩

theorem text_bind {A B : Type} (x : Straight A) (k : A → Straight B) :
    (x >>= k).text = x.text ++ (k x.val).text := rfl

theorem text_pure {A : Type} (a : A) : (pure a : Straight A).text = [] := rfl

def read {A : Type} (name : Slot) (p : A) : Straight A := ⟨p,[.get name]⟩
def write {A : Type} (name : Slot) (p : A) : Straight A := ⟨p,[.put name]⟩

private def lit (x : ℕ) : Straight ℕ := ⟨x,[.literal x]⟩
private def plus (a b : ℕ) : Straight ℕ := ⟨a+b,[.add]⟩
private def times (a b : ℕ) : Straight ℕ := ⟨a*b,[.multiply]⟩

structure Header where
  capacity : ℕ
  side : ℕ
  levels : ℕ
  trail : ℕ
  store : ℕ
  term : ℕ
  spare : ℕ
  block : ℕ
  serial : ℕ
  slots : ℕ

def header (d : Curve.Sizes) : Straight Header := do
  let n ← read .capacity d.capacity
  let w ← read .side d.side
  let l ← read .levels d.levels
  let t ← read .trail d.trail
  let six ← lit 6
  let cap ← write .fuel (← times six n)
  let term ← write .term (← times (← lit 2048) w)
  let spare ← write .spare (← plus (← plus (← times (← lit 4) n) six) (← times six cap))
  let blk ← write .block (← plus n spare)
  let seq ← write .serial (← plus (← times (← lit 31) cap) (← lit 12))
  let slots ← write .slots (← plus (← plus blk blk) seq)
  pure ⟨n,w,l,t,cap,term,spare,blk,seq,slots⟩

theorem header_exact (h : Curve.Balanced d) (short : d.levels*d.levels ≤ d.side) :
    let q := (header d).val
    q.capacity = d.capacity ∧ q.side = d.side ∧ q.levels = d.levels ∧ q.trail = d.trail ∧
    q.store = Fuel.store d.capacity ∧
    q.term = (slotRoom h short).term ∧ q.term = (rowRoom h short).term ∧
    q.levels = (slotRoom h short).interval ∧ q.levels = (rowRoom h short).interval ∧
    q.spare = Bank.spare q.capacity q.store ∧ q.block = Bank.block q.capacity q.store ∧
    q.serial = serialBudget q.store ∧ q.slots = Bank.size q.capacity q.store := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact congrArg (· + serialBudget (Fuel.store d.capacity))
    (two_mul (Bank.block d.capacity (Fuel.store d.capacity))).symm

theorem header_time (d : Curve.Sizes) (b : Stage → ℕ) :
    clock b (header d).text = 26 := by
  simp only [header,text_bind,text_pure,read,write,lit,plus,times,
    List.cons_append,List.nil_append]
  simp [clock,actual]

theorem header_calls (d : Curve.Sizes) : calls (header d).text = [] := by
  simp only [header,text_bind,text_pure,read,write,lit,plus,times,
    List.cons_append,List.nil_append]
  rfl

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
