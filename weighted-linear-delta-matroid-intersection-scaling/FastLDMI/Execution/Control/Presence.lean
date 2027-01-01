import FastLDMI.Execution.Control.Products
import FastLDMI.Blocking.Pipe.Tier.LitePresence

/-! A page support summary is built by one scalar zero test per listed address. The accumulator scans the full list even after a successful test. -/

namespace FastLDMI.Steps.Arithmetic
open Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
variable {I K : Type} [Field K] [DecidableEq K]

namespace Trigger
open Control

def scan (x : I → K) : List I → Calc Bool
  | [] => ⟨false,[(.branch,[])]⟩
  | i::l =>
    let u := decide (x i ≠ 0)
    let y := scan x l
    ⟨u || y.value,[(.tag,[]),(.load,[]),(.load,[]),(.fetch,[]),(.zero,[]),(.jump,[])] ++
      y.record ++ [(.arithmetic,[])]⟩

theorem scan_exact (x : I → K) (l : List I) :
    (scan x l).value = l.any (fun i => decide (x i ≠ 0)) ∧
    (scan x l).record.length = 1+7*l.length ∧
    ((scan x l).record.map Prod.fst).count .zero = l.length := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i l ih =>
    simp only [scan,ih.1,List.any_cons,List.length_append,List.length_cons,List.length_nil,
      ih.2.1,List.map_append,List.count_append,ih.2.2]
    simp
    omega

def lightRun (l : List I) (x : I → K) : Calc Bool :=
  let y := scan x l
  ⟨y.value,mark [.load,.load,.store,.store,.jump] ++ y.record ++ mark [.load,.store,.jump]⟩

theorem light_exact (l : List I) (x : I → K) :
    (lightRun l x).Agrees (light l x) := by
  constructor
  · exact (scan_exact x l).1
  simp only [lightRun,mark,List.length_append,List.length_map,List.length_cons,List.length_nil,
    (scan_exact x l).2.1,light,readNode,fields,callWith,sendArgs,produce,returnArgs,
    test1,fetch1,store1,pass1]
  omega

end Trigger

end FastLDMI.Steps.Arithmetic
