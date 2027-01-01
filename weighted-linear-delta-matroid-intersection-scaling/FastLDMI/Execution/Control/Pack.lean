import FastLDMI.Execution.Control.Reports
import FastLDMI.Blocking.Pipe.Tier.LitePageLoad

/-! Support summaries for a terminal bid are computed while packing each page. Padding uses the published per-page bound, and the source list is scanned once. -/

namespace FastLDMI.Steps.Arithmetic
open Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
variable {I X K D : Type} [LinearOrder I] [Fintype I] [LinearOrder X] [Fintype X]
  [Field K] [DecidableEq K] {s : Domain I} {n t : ℕ}

namespace Trigger
open Control

def charge {A : Type} (x : Calc A) : MM.Result A :=
  ⟨x.value,x.record.length⟩

theorem restore {A : Type} {x : Calc A} {y : MM.Result A}
    (a : x.Agrees y) : charge x = y := by
  rw [charge,a.1,a.2]

def load (l : List I) (x : I → K) : MM.Result (Page I K) :=
  let b := charge (lightRun l x)
  let y := fun i => if i ∈ l.toFinset then x i else 0
  ⟨⟨y,b.value⟩,callWith 2+b.cost+produce 2+test1+
    l.length*(readNode 2+fetch1+fetch1+store1+pass1)⟩

omit [Fintype I] in
theorem load_exact (l : List I) (x : I → K) : load l x = Page.load l x := by
  simp only [load,Page.load,restore (light_exact l x)]

theorem load_fits (o : Arms.Dag.Order I) (s : Domain I) (j : ℕ) (x : I → K) :
    (load (entries o (s.tile j)) x).cost ≤ 32*(s.width+1) := by
  rw [load_exact];exact Row.load_budget ..

def fill (o : Arms.Dag.Order I) (s : Domain I) (x : I → K) :=
  MM.tabulate (MM.Bound.given s.levels) fun j =>
    MM.Result.mk (load (entries o (s.tile j.val)) x).value (32*(s.width+1))

theorem fill_eq (o : Arms.Dag.Order I) (s : Domain I) (x : I → K) :
    fill o s x = Row.loadPages o s x := by
  simp only [fill,load_exact,Row.loadPages]

def store (o : Arms.Dag.Order I) (s : Domain I) (x : I → K) : MM.Result (Row I K) :=
  let p := fill o s x
  let b := charge (lightRun (entries o s.sources) x)
  let q := fun n => if h : n < s.levels then p.value ⟨n,h⟩ else ⟨0,false⟩
  let clear := o.axis.len*(test1+2*fetch1+test1+store1+pass1)
  ⟨⟨Blocking.Route.Pipe.erase s.ordinary x,b.value,q⟩,
    clear+callWith 3+p.cost+callWith 2+b.cost+produce 3⟩

theorem store_exact (o : Arms.Dag.Order I) (s : Domain I) (x : I → K) :
    store o s x = Row.pack o s x := by
  simp only [store,fill_eq,restore (light_exact _ _),Row.pack]

end Trigger

end FastLDMI.Steps.Arithmetic
