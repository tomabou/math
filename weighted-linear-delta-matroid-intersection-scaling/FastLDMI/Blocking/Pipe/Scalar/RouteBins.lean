import FastLDMI.Blocking.Pipe.Scalar.BinLoad

/-! Run the backward sweep after registration. A single full index scan is enough to load every row block. -/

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

def enqueue (jobs : Finset (Fin n)) (p : CursorMap n) (k : ℕ) :=
  let a := init n k
  let t := load jobs p k a.value (List.finRange n)
  Result.mk t.value (callWith 2+a.cost+callWith 5+t.cost+produce 1)

theorem enqueue_ok (jobs : Finset (Fin n)) (p : CursorMap n) (k : ℕ) :
    Queued jobs p (enqueue jobs p k).value k := by
  constructor
  · intro a h y
    simp only [enqueue,init_value,load_value _ _ _ h y]
    exact (List.nodup_finRange n).filter _
  intro a h y i
  simp only [enqueue,init_value,load_value _ _ _ h y]
  simp

theorem enqueue_cost (jobs : Finset (Fin n)) (p : CursorMap n) (k : ℕ) :
    (enqueue jobs p k).cost ≤ 90*(n+k+1) := by
  have u := init_cost n k
  have v := load_cost jobs p k (init n k).value (List.finRange n)
  rw [List.length_finRange] at v
  simp only [enqueue]
  scalar_charges

namespace Survey
variable {z : Survey n V W K}

def run (z : Survey n V W K) (jobs : Finset (Fin n)) (p : CursorMap n) (k : ℕ) :=
  let a := enqueue jobs p k
  let y := z.pass k a.value p
  Result.mk y.value (callWith 3+a.cost+callWith 4+y.cost+produce 1)

theorem run_correct (h : Cost z t δ) 
    (b : ∀ i ∈ jobs, bound z.width z.value z.active i (p i)) (e : ∀ i ∈ jobs, p i ≤ k)
    (i : Fin n) (m : i ∈ jobs) :
    final z.width z.value z.active i ((z.run jobs p k).value i) :=
  pass_correct h (enqueue_ok _ _ _) ⟨b,fun j u r => False.elim ((not_lt.mpr (e j u)) r)⟩ i m

theorem outside (z : Survey n V W K) (v : Queued jobs p q k) (i : Fin n) (m : i ∉ jobs)
    (h : Cost z t δ) : (z.pass k q p).value i = p i := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih =>
    have b : i ∉ failed z.width z.value z.active q k := fun u =>
      m ((failed_iff h.large v i).mp u).1.1
    simp only [pass,find_eq h]
    rw [ih (v.next v.moved),retire_value,if_neg b]

end Survey

end Pointer

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
