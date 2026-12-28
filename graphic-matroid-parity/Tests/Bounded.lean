import GMP.Bounded.Program
import GMP.Bounded.Syntax
import GMP.Execution.Append

/-!
# Direct execution of a checked sparse client

The input is a read key, a write key with its value and a capacity.
Neither the client nor the three library bodies requires a literal
index larger than one. The two keys can be arbitrary.
-/

namespace GMP.BoundedExample

open Execution Execution.Bounded
open GMP.Cost (Sparse)

def client (F : Type) : Code F (ℕ × (ℕ × ℕ) × ℕ) ℕ :=
  .pipe (.frame (.pipe (.frame .reserve) (.input .swap .sparseWrite)))
    (.observe (.input (.pair (.snd .arg) (.fst .arg)) .sparse))

def expected (n i j : ℕ) : List Event :=
  headerEvents ++ .assign :: (updateEvents n i ++ .assign :: loadEvents n j)

theorem checked (F : Type) :
    Library F ∧ Constants.literals (client F) = [] ∧ (client F).noFill = true :=
  ⟨syntax_checked F,rfl,rfl⟩

variable (F : Type) [Field F] [DecidableEq F]

theorem run (j i v n : ℕ) :
    (client F).Safe (j,(i,v),n)
      ((if i = j ∧ i < n then v else 0), expected n i j) := by
  let a := (Table.make n).1
  let b := (Table.write (a,i,v)).1
  let first := (a,headerEvents)
  let second := (b,updateEvents n i)
  let last := (b.value j,loadEvents n j)
  change Physical.join
    (Physical.carry (fun r : (ℕ × ℕ) × ℕ =>
      Physical.join (Physical.carry (reserve F) r)
        (fun t => write F (t.2,t.1))) (j,(i,v),n))
    (fun w => read F (w.2,w.1)) _
  have size : a.size = n := rfl
  have final : b.size = n ∧ b.value j = if i = j ∧ i < n then v else 0 := by
    by_cases hi : i < n
    · simp only [b,Table.write,choose,op,size,hi,decide_true,ite_true,
        Sparse.changed_size,Sparse.changed_value]
      exact ⟨trivial,rfl⟩
    simp only [b,Table.write,choose,op,size,hi,decide_false,Bool.false_eq_true,
      ite_false,pureVal,and_false]
    exact ⟨trivial,rfl⟩
  refine ⟨((j,b),first.2 ++ .assign :: second.2),?_,last,?_,?_⟩
  · refine ⟨(b,first.2 ++ .assign :: second.2),?_,rfl⟩
    refine ⟨(((i,v),first.1),first.2),?_,second,?_,rfl⟩
    · exact ⟨first,by rw [reserve_only]; rfl,rfl⟩
    · change Bounded.write F (a,i,v) second
      rw [write_only]
      rfl
  · change read F (b,j) last
    rw [read_only,final.1]
    rfl
  · exact Prod.ext final.2 rfl

theorem cost (j i n : ℕ) :
    (expected n i j).length =
      if i < n then (if j < n then 96 else 62) else (if j < n then 48 else 14) := by
  simp only [expected,List.length_append,List.length_cons,Blocks.write_length,Blocks.read_length]
  split_ifs <;> rfl

/-- A stale inverse position may exceed the capacity by any amount. -/
theorem stale (n j i : ℕ) (h : n ≤ j) :
    (index F).eval (j,decide (j < n)) = (0,[.guard,.assign,.arithmetic,.assign,.arithmetic]) ∧
    (load F).eval ((1,0,#[j,i,i]),0) = (0,loadEvents 1 0) := by
  constructor
  · simp [index_run,Nat.not_lt.mpr h]
  · exact load_run F (Table.realizes_make 1 #[j,i,i] rfl) 0

end GMP.BoundedExample
