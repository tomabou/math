import FastLDMI.Blocking.Pipe.Scalar.Retirement

/-! The dictionary of lists contains exactly the columns that are waiting at each positive block. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}


namespace Pointer
variable {A : Table n K} {loc : Fin n → Bool}
    {jobs : Finset (Fin n)} {p p' : CursorMap n} {q q' : Bins n}
    {width : ℕ} {xs ys : List (Fin n)}

def retire (k : ℕ) : List (Fin n) → CursorMap n → Result (CursorMap n)
  | [],p => ⟨p,test1+produce 1⟩
  | i::is,p =>
    let t := retire k is (Function.update p i k)
    ⟨t.value,readNode 2+store1+callWith 3+t.cost+produce 1⟩

theorem retire_value (k : ℕ) (xs : List (Fin n)) (p : CursorMap n) (i : Fin n) :
    (retire k xs p).value i = if i ∈ xs then k else p i := by
  induction xs generalizing p with
  | nil => simp [retire]
  | cons j js ih =>
    simp only [retire,ih,List.mem_cons,Function.update_apply]
    by_cases h : i = j <;> simp [h]

theorem retire_cost (k : ℕ) (xs : List (Fin n)) (p : CursorMap n) :
    (retire k xs p).cost ≤ 18*(xs.length+1) := by
  induction xs generalizing p with
  | nil => simp only [retire];scalar_charges
  | cons i is ih =>
    have y := ih (Function.update p i k)
    simp only [retire,List.length_cons]
    scalar_charges

def registerAt (q : Bins n) (k : ℕ) (ys : List (Fin n)) :=
  let z := concat ys (q k)
  Result.mk (Function.update q k z.value) (fetch1+callWith 2+z.cost+store1+produce 1)

theorem registerAt_cost (q : Bins n) (k : ℕ) (ys : List (Fin n)) :
    (registerAt q k ys).cost ≤ 35*(ys.length+1) := by
  have := concat_cost ys (q k)
  simp only [registerAt];scalar_charges

structure Queued (jobs : Finset (Fin n)) (p : CursorMap n) (q : Bins n) (t : ℕ) : Prop where
  simple : ∀ k, 0 < k → k ≤ t → (q k).Nodup
  exact : ∀ k, 0 < k → k ≤ t → ∀ i, i ∈ q k ↔ i ∈ jobs ∧ p i = k

structure Sound (w : ℕ) (A : Table n K) (live : Fin n → Bool) (jobs : Finset (Fin n))
    (p : CursorMap n) (t : ℕ) : Prop where
  high : ∀ i ∈ jobs, bound w A live i (p i)
  settled : ∀ i ∈ jobs, t < p i → hit w A live (p i-1) i

theorem Sound.done (h : Sound width A loc jobs p 0) (i : Fin n) (m : i ∈ jobs) :
    final width A loc i (p i) :=
  ⟨h.high i m,or_iff_not_imp_left.mpr (fun e => h.settled i m (by omega))⟩

end Pointer

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
