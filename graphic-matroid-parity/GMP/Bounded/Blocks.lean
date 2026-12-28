import GMP.Bounded.Library

/-!
# Replacing only the sparse calls in an ordered transcript

Each block is either unchanged or the result of implementing the
same request with the checked library. No permutation, deletion
of arbitrary events or change to the other operations is permitted.
-/

namespace GMP.Execution.Bounded

open GMP.Cost (Sparse)
open Physical (Run only)

inductive Blocks : List Event → List Event → Prop where
  | same (e : List Event) : Blocks e e
  | alloc (n : ℕ) : Blocks (Table.make n).2 headerEvents
  | load (s : Sparse) (i : ℕ) : Blocks (Table.read (s,i)).2 (loadEvents s.size i)
  | store (s : Sparse) (i v : ℕ) :
      Blocks (Table.write (s,i,v)).2 (updateEvents s.size i)
  | append {u u' v v' : List Event} :
      Blocks u u' → Blocks v v' → Blocks (u ++ v) (u' ++ v')

namespace Blocks

variable {e f : List Event}

theorem cons (x : Event) (h : Blocks e f) : Blocks (x :: e) (x :: f) :=
  append (same [x]) h

theorem read_length (n i : ℕ) : (loadEvents n i).length = if i < n then 36 else 2 := by
  by_cases h : i < n
  · rw [loadEvents,ite_eq_left h,ite_eq_left h]; rfl
  · rw [loadEvents,ite_eq_right h,ite_eq_right h]; rfl

theorem write_length (n i : ℕ) : (updateEvents n i).length = if i < n then 50 else 2 := by
  by_cases h : i < n
  · rw [updateEvents,ite_eq_left h,ite_eq_left h]; rfl
  · rw [updateEvents,ite_eq_right h,ite_eq_right h]; rfl

/-- Only a rejected read can shorten a transcript.
The largest expansion is 36/24. -/
theorem lengths (h : Blocks e f) :
    2*f.length ≤ 3*e.length ∧ e.length ≤ 12*f.length := by
  induction h with
  | same => omega
  | alloc =>
    change 2*8 ≤ 3*6 ∧ 6 ≤ 12*8
    decide
  | load s i =>
    change 2*(loadEvents s.size i).length ≤ 3*24 ∧ 24 ≤ 12*(loadEvents s.size i).length
    rw [read_length]
    split <;> decide
  | store s i v =>
    rw [write_length]
    by_cases lt : i < s.size
    · simp only [Table.write,choose,op,lt,decide_true,ite_true]
      exact ⟨by decide,by decide⟩
    · simp only [Table.write,choose,op,lt,decide_false,Bool.false_eq_true,ite_false,pureVal]
      exact ⟨by decide,by decide⟩
  | append _ _ ih jh =>
    rw [List.length_append,List.length_append]
    omega

end Blocks

/-- A run with exactly the same answer and with a unique transcript
obtained by the indicated local changes. -/
def Sim {X : Type} (r : Run X) (z : Log X) : Prop :=
  ∃ f, r = only (z.1,f) ∧ Blocks z.2 f

namespace Sim

variable {X Y W : Type}

theorem same (z : Log X) : Sim (only z) z := ⟨z.2,rfl,.same _⟩

theorem reserve (F : Type) [Field F] [DecidableEq F] (n : ℕ) :
    Sim (Bounded.reserve F n) (Table.make n) :=
  ⟨_,reserve_only F n,.alloc n⟩

theorem read (F : Type) [Field F] [DecidableEq F] (x : Sparse × ℕ) :
    Sim (Bounded.read F x) (Table.read x) :=
  ⟨_,read_only F x.1 x.2,.load _ _⟩

theorem write (F : Type) [Field F] [DecidableEq F] (x : Sparse × ℕ × ℕ) :
    Sim (Bounded.write F x) (Table.write x) :=
  ⟨_,write_only F x.1 x.2.1 x.2.2,.store _ _ _⟩

end Sim

end GMP.Execution.Bounded
