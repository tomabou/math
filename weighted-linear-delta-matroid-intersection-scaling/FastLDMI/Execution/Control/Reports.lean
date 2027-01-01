import FastLDMI.Execution.Control.Presence

/-! A report query reads the source flag and precisely the requested number of page flags. It never receives a row vector. -/

namespace FastLDMI.Steps.Arithmetic
open Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
variable {K : Type} {n t : ℕ}

namespace Trigger
open Control

def pages (f : ℕ → Bool) : ℕ → Calc Bool
  | 0 => ⟨false,[]⟩
  | n+1 =>
    let y := pages f n
    ⟨y.value || f n,y.record ++
      [(.branch,[]),(.arithmetic,[n,n+1]),(.fetch,[n]),(.arithmetic,[]),(.jump,[])]⟩

theorem pages_exact (f : ℕ → Bool) (n : ℕ) :
    (pages f n).value = (List.range n).any f ∧
    (pages f n).record.length = 5*n ∧
    ((pages f n).record.map Prod.fst).count .fetch = n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [pages,List.range_succ,List.any_append,ih.1,List.length_append,ih.2.1,
      List.map_append,List.count_append,ih.2.2]
    simp
    omega

theorem pages_within (f : ℕ → Bool) (h : n ≤ t) : Within t (pages f n).record := by
  induction n with
  | zero => simp [pages,Within]
  | succ n ih =>
    rw [pages]
    exact within_join.mpr ⟨ih (by omega),by simp [Within];omega⟩

def reportRun (r : Report K) (n : ℕ) : Calc Bool :=
  let z := pages r.pages n
  ⟨r.source || z.value,mark [.load,.load,.load,.load,.store,.store,.jump] ++ z.record ++
    mark [.arithmetic,.load,.store,.jump]⟩

theorem report_exact (r : Report K) (n : ℕ) :
    (reportRun r n).Agrees (r.test n) ∧ Within n (reportRun r n).record := by
  refine ⟨⟨?_,?_⟩,within_join.mpr ⟨within_join.mpr ⟨bare _ _,pages_within _ le_rfl⟩,bare _ _⟩⟩
  · simp only [reportRun,Report.test,(pages_exact _ _).1]
  simp only [reportRun,mark,List.length_append,List.length_map,List.length_cons,List.length_nil,
    (pages_exact _ _).2.1,Report.test,fields,callWith,sendArgs,produce,returnArgs,
    test1,fetch1,store1,pass1,arith1]
  omega

end Trigger

end FastLDMI.Steps.Arithmetic
