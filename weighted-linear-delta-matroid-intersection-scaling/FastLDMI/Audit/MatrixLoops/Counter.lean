import FastLDMI.Audit.Tabulate
import FastLDMI.Audit.Field.Counter

/-! # Decreasing counters for the matrix language

The counter is both the remaining length and, after decrement, the array
address. Only a test, a decrement and a single write or addition are charged
besides the entry program. The last test is also charged. The proof uses a
list to compare two descriptions of the loop, but `down` uses no such list.
-/

namespace FastLDMI.Audit.MatrixLoops
open MM FieldCheck.Counter

variable {n k : ℕ} {A B : Type}

/-- A loop can deposit a single slot or add a scalar. In the write case
`none` denotes an uninitialized cell. No iteration inspects its old value. -/
inductive Sink (n : ℕ) : Type → Type → Type 1 where
  | write {A : Type} : Sink n A (Fin n → Option A)
  | add {A : Type} [Add A] : Sink n A A

def Sink.put (op : Sink n A B) (i : Fin n) (v : A) (s : B) : B :=
  match op with
  | .write => Function.update s i (some v)
  | @add _ _ a => @Add.add _ a v s

def down (op : Sink n A B) (f : Fin n → Result A) :
    (k : ℕ) → k ≤ n → B → Result B
  | 0,_,s => ⟨s,1⟩
  | k+1,h,s =>
    let i : Fin n := ⟨k,h⟩
    let z := f i
    let y := down op f k (Nat.le_of_succ_le h) (op.put i z.value s)
    ⟨y.value,1+1+z.cost+1+y.cost⟩

private theorem visits_last (t : Fin n → ℕ) (l : List (Fin n)) (i : Fin n) :
    visits t (l ++ [i]) = 1+1+t i+1+visits t l := by
  induction l with
  | nil => simp only [List.nil_append,visits]; omega
  | cons j l ih => rw [List.cons_append,visits,ih,visits]; omega

theorem down_exact (op : Sink n A B) (f : Fin n → Result A) (h : k ≤ n) (s : B) :
    down op f k h s =
      ⟨(order h).foldr (fun i a => op.put i (f i).value a) s,
       visits (fun i => (f i).cost) (order h)⟩ := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [down,ih,order_succ,List.foldr_append,visits_last]
    rfl

/-- One allocation and one initialization of the countdown. The initial
state may be any contents of the allocated address range. -/
def store (d : Bound n) (f : Fin n → Result A) (old : Fin n → Option A) :=
  let y := down .write f d.length d.correct.le old
  Result.mk y.value (1+1+y.cost)

private theorem store_fold (f : Fin n → Result A) (l : List (Fin n)) (old : Fin n → Option A) :
    l.foldr (fun i a => Sink.write.put i (f i).value a) old =
      (Tabulate.loop f old l).value := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons,ih,Tabulate.loop]; rfl

theorem store_exact (d : Bound n) (f : Fin n → Result A) (old : Fin n → Option A) :
    store d f old = ⟨fun i => some ((tabulate d f).value i),(tabulate d f).cost⟩ := by
  rw [← Tabulate.exact d f old,d.eq_given]
  simp only [store,Bound.given,down_exact,order_all,store_fold,
    Tabulate.run,Tabulate.loop_time]

theorem initialized (d : Bound n) (f : Fin n → Result A) (old : Fin n → Option A)
    (i : Fin n) : ((store d f old).value i).isSome := by
  rw [store_exact]; rfl

/-- Erasing initialization tags is a change of view. The next theorem
identifies the returned array and its precise clock for every stale array. -/
def table (d : Bound n) (f : Fin n → Result A) (old : Fin n → Option A) :=
  let y := store d f old
  Result.mk (fun i => (y.value i).get (initialized d f old i)) y.cost

theorem table_exact (d : Bound n) (f : Fin n → Result A) (old : Fin n → Option A) :
    table d f old = tabulate d f := by
  simp only [table,store_exact,Option.get_some]

section
variable [Zero A] [Add A]

/-- Initialize the counter and scalar accumulator, then evaluate the
entries from the last down to zero, adding each on the left. -/
def sum (d : Bound n) (f : Fin n → Result A) :=
  let y := down .add f d.length d.correct.le 0
  Result.mk y.value (1+1+y.cost)

private theorem summed (f : Fin n → Result A) (l : List (Fin n)) :
    accumulate f l =
      ⟨l.foldr (fun i a => (f i).value + a) 0,visits (fun i => (f i).cost) l⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [accumulate,ih,List.foldr_cons,visits]

theorem sum_exact (d : Bound n) (f : Fin n → Result A) :
    sum d f = addUp d f := by
  rw [d.eq_given]
  simp only [sum,Bound.given,down_exact,order_all,addUp,summed]
  rfl

end
end FastLDMI.Audit.MatrixLoops
