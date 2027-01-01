import FastLDMI.Blocking.Pipe.Scalar.PointerSlack

/-! A backward sweep by row blocks. Exactly one pending-list query is made at each block. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : Processor} {d : Curve.Sizes}


namespace Pointer
variable {A : Table n K} {loc : Fin n → Bool}
    {jobs : Finset (Fin n)} {p p' : CursorMap n} {q q' : Bins n}
    {width : ℕ} {xs ys : List (Fin n)}

structure Survey (n : ℕ) (V W K : Type) where
  seed : Processor
  base : ℕ
  group : ℕ
  width : ℕ
  buffer : Buffer V W K
  aperture : Aperture n V W
  active : Fin n → Bool

namespace Survey
variable (z : Survey n V W K)

def value := matrix z.buffer z.aperture

def find (k : ℕ) (q : Bins n) :=
  let r := rows n z.width k
  let y := batches z.group
    (check z.seed z.base z.group z.buffer z.aperture z.active r.value) (q (k+1))
  let m := misses (q (k+1)) y.value
  Result.mk m.value (fields 7+arith1+fetch1+callWith 3+r.cost+callWith 3+y.cost+
    callWith 2+m.cost+produce 1)

def pass : ℕ → Bins n → CursorMap n → Result (CursorMap n)
  | 0,_,p => ⟨p,test1+produce 1⟩
  | k+1,q,p =>
    let y := z.find k q
    let b := registerAt q k y.value
    let u := retire k y.value p
    let v := pass k b.value u.value
    ⟨v.value,test1+arith1+3*callWith 3+y.cost+b.cost+u.cost+callWith 4+v.cost+produce 1⟩

structure Cost (t δ : ℕ) : Prop where
  rule : Coupon z.seed z.base z.width z.group δ t
  grouped : 0 < z.group
  large : 0 < z.width
  rank : z.buffer.pending.length ≤ δ

variable {z}

theorem find_eq (h : Cost z t δ) (q : Bins n) (k : ℕ) :
    (z.find k q).value = failed z.width z.value z.active q k := by
  have v := check_rule h.rule h.large h.grouped z.buffer z.aperture z.active
    (rows n z.width k).value (clipped_size ..) h.rank
  have y := (batches_spec v (q (k+1))).1
  simp only [find,y,misses_value];rfl

theorem pass_correct (h : Cost z t δ) (v : Queued jobs p q k)
    (u : Sound z.width z.value z.active jobs p k) (i : Fin n) (m : i ∈ jobs) :
    final z.width z.value z.active i ((z.pass k q p).value i) := by
  induction k generalizing p q with
  | zero => exact u.done i m
  | succ k ih =>
    simp only [pass,find_eq h]
    exact ih (v.next v.moved) (u.next v h.large)

end Survey

end Pointer

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
