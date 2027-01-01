import FastLDMI.CounterAudit.Cut

/-! Carry the two child sizes while distributing the rows, then compare the saved counters. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

private def both (p : List V × List V) : Sized V × Sized V := (view p.1,view p.2)

def distribute (f : V → Bool) : List V → Measured (Sized V × Sized V)
  | [] => ⟨(⟨[],0⟩,⟨[],0⟩),4⟩
  | x::l =>
    let q := distribute f l
    let y := q.result
    ⟨if f x then (prepend x y.1,y.2) else (y.1,prepend x y.2),q.time+16⟩

theorem distribute_ok (f : V → Bool) (l : List V) :
    distribute f l = observe both (partitionRows f l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases e : f x <;> simp only [distribute,ih,observe,partitionRows,e] <;> rfl

variable [DecidableEq V]

def orderedBySize (l r : List V) : Measured (Sized V × Sized V) :=
  let m := markList l r
  let t := distribute m.result l
  let b : Steps.Evaluation Bool :=
    ⟨decide (t.result.1.size ≤ t.result.2.size),[.load,.load,.compare,.branch]⟩
  ⟨if b.value then t.result else t.result.swap,m.time+t.time+(9+b.events.length)⟩

theorem orderedBySize_ok (l r : List V) :
    orderedBySize l r = observe both (ordered l r) := by
  simp only [orderedBySize,distribute_ok,observe,ordered,both,view,decide_eq_true_eq]
  split <;> rfl

structure Halves (V K : Type) where
  left : Sized V
  right : Sized V
  column : V → K
  root : Tree V

def halves (x : DNS.Fork V K) : Halves V K :=
  ⟨view x.left,view x.right,x.column,encode x.root⟩

variable [Field K] [DecidableEq K]

def divideAt (B : Matrix V V K) (m : V → V) (xs : List V) (k : ℕ) (v : V)
    (l : List V) (s : Tree V) : Measured (Halves V K) :=
  let a := doubled B m (l.headD v) l k 1 s
  let w := orderedBySize l a.result.2
  let f := factor B w.result.1.data w.result.2.data
  let t := trim B xs w.result.1.data a.result.1
  ⟨⟨w.result.1,w.result.2,f.result,t.result⟩,a.time+w.time+f.time+t.time+30⟩

theorem divideAt_ok (B : Matrix V V K) (m : V → V) (xs : List V) (k : ℕ) (v : V)
    (l : List V) (s : Seg V) :
    divideAt B m xs k v l (encode s) = observe halves (DNS.cut B m xs k v l s) := by
  simp only [divideAt,doubled_ok,observe,project,orderedBySize_ok,both,view,trim_ok]
  rfl

end Sizes
end
end FastLDMI.CounterAudit
