import FastLDMI.Blocking.Pipe.Tier.ClipTime
import FastLDMI.Execution.Steps.Events

/-! One stored row and two bit reads supply both tests in a scatter iteration. -/

namespace FastLDMI.BranchCosts
open LDMI Steps Blocking.Tree Blocking.Tree.Tier
open Blocking.Route.Pipe.Memo.Conveyor.Scalar Control

open MM.Schur (Flags mask mem_mask)
noncomputable section
variable {n : ℕ}

abbrev Rows (n : ℕ) := Fin n → Bool × Fin n × Bool

def registered (u : Rows n) : Latch (Fin n) :=
  ⟨fun i => (u i).1,fun i => (u i).2.1,fun i => (u i).2.2⟩

def marked (z : Flags n × ℕ) := (mask z.1,z.2)

theorem mark_one (z : Flags n) (i : Fin n) :
    mask (Function.update z i true) = insert i (mask z) := by
  ext j
  by_cases e : j = i <;> simp [mem_mask,e]

/-- Test for a positive count, decrement, compute the current suffix head,
save it and pass three arguments to the recursive call. -/
def descend : List Event :=
  [.compare,.branch,.arithmetic,.arithmetic,.store,.store,.store,.store,.jump,.load,.load,.load]

/-- Restore the saved head and the two return slots. Read the row pointer
and its fields, the two input mask cells, and share the first bit across
the two tests. The two stores on the first branch are ordered even for a
self-loop. Neither branch can change the input mask. -/
def tick (u : Rows n) (q : Flags n) (i : Fin n) (z : Flags n × ℕ) :
    Evaluation (Flags n × ℕ) :=
  let t := u i
  let j := t.2.1
  let b := q i
  let h := b && t.1 && q j
  let p := b && t.2.2
  let d := if h then Function.update (Function.update z.1 j true) i true else z.1
  let c := if p then z.2+1 else z.2
  ⟨(d,c),[.load,.load,.load,.fetch,.load,.load,.load,.load,.fetch,.fetch,
    .arithmetic,.arithmetic,.literal,.branch] ++
    (if h then [.store,.store] else [.load]) ++ [.arithmetic,.literal,.branch] ++
    (if p then [.arithmetic] else [.load]) ++ [.load,.load,.store,.store,.jump]⟩

def marksPair (u : Rows n) (q : Flags n) (i : Fin n) : Prop :=
  i ∈ mask q ∧ (registered u).lock i ∧ (registered u).arm i ∈ mask q

def billsFee (u : Rows n) (q : Flags n) (i : Fin n) : Prop :=
  i ∈ mask q ∧ (registered u).paid i

instance (u : Rows n) (q : Flags n) (i : Fin n) : Decidable (marksPair u q i) := by
  unfold marksPair
  infer_instance

instance (u : Rows n) (q : Flags n) (i : Fin n) : Decidable (billsFee u q i) := by
  unfold billsFee
  infer_instance

theorem tick_value (u : Rows n) (q : Flags n) (i : Fin n) (z : Flags n × ℕ) :
    marked (tick u q i z).value =
      (if marksPair u q i then insert i (insert ((registered u).arm i) (marked z).1)
        else (marked z).1,
       if billsFee u q i then (marked z).2+1 else (marked z).2) := by
  simp only [marksPair,billsFee,registered,mem_mask,marked,tick,Bool.and_eq_true,and_assoc]
  split <;> simp only [mark_one]

theorem tick_time (u : Rows n) (q : Flags n) (i : Fin n) (z : Flags n × ℕ) :
    descend.length + (tick u q i z).events.length = 35 + (if marksPair u q i then 2 else 1) := by
  simp only [marksPair,registered,mem_mask,tick,Bool.and_eq_true,and_assoc]
  split <;> split <;> rfl

end
end FastLDMI.BranchCosts
