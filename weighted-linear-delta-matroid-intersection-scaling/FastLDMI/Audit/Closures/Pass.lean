import FastLDMI.Audit.Closures.Bins

/-! Bounded backward sweep following registration. One read of the pending
slot is shared by the batches and the miss collector. There is no runtime
range test at a `find` or `registerAt`; the loop invariant certifies both. -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Pointer.Bounded
open FastLDMI.Steps Control
open MM (Result Bound tabulate)
noncomputable section
variable {n k j : ℕ}
variable {V W K : Type} [Field K] [DecidableEq K] {a : Tray n k} {q : Bins n}
  (z : Survey n V W K)

def fetch (a : Tray n k) (j : ℕ) (h : j+1 ≤ k) :=
  let xs := a ⟨j+1,Nat.lt_succ_of_le h⟩
  let r := rows n z.width j
  let y := batches z.group
    (check z.seed z.base z.group z.buffer z.aperture z.active r.value) xs
  let m := misses xs y.value
  Result.mk m.value (fields 7+arith1+fetch1+callWith 3+r.cost+callWith 3+y.cost+
    callWith 2+m.cost+produce 1)

theorem fetch_ok (b : Agrees a q) (h : j+1 ≤ k) :
    fetch z a j h = z.find j q := by
  unfold fetch Survey.find
  rw [b ⟨j+1,Nat.lt_succ_of_le h⟩]

def put (a : Tray n k) (j : Fin (k+1)) (ys : List (Fin n)) :=
  let u := concat ys (a j)
  Result.mk (Function.update a j u.value) (fetch1+callWith 2+u.cost+store1+produce 1)

theorem put_ok (b : Agrees a q) (j : Fin (k+1)) (ys : List (Fin n)) :
    Agrees (put a j ys).value (registerAt q j.val ys).value ∧
      (put a j ys).cost = (registerAt q j.val ys).cost := by
  simp only [put,registerAt,b j,and_true]
  intro i
  simp only [Function.update_apply,Fin.ext_iff]
  split <;> first | rfl | exact b i

def drain : (j : ℕ) → j ≤ k → Tray n k → CursorMap n → Result (CursorMap n)
  | 0,_,_,p => ⟨p,test1+produce 1⟩
  | j+1,h,a,p =>
    let y := fetch z a j h
    let b := put a ⟨j,Nat.lt_succ_of_le (Nat.le_of_succ_le h)⟩ y.value
    let u := retire j y.value p
    let v := drain j (Nat.le_of_succ_le h) b.value u.value
    ⟨v.value,test1+arith1+3*callWith 3+y.cost+b.cost+u.cost+callWith 4+v.cost+produce 1⟩

theorem drain_ok (b : Agrees a q) (h : j ≤ k) (p : CursorMap n) :
    drain z j h a p = z.pass j q p := by
  induction j generalizing a q p with
  | zero => rfl
  | succ j ih =>
    obtain ⟨m,c⟩ := put_ok b ⟨j,Nat.lt_succ_of_le (Nat.le_of_succ_le h)⟩ (z.find j q).value
    simp only [drain,Survey.pass,fetch_ok z b h,c,ih m]

def run (jobs : Finset (Fin n)) (p : CursorMap n) (k : ℕ) :=
  let a := enter jobs p k
  let y := drain z k le_rfl a.value p
  Result.mk y.value (callWith 3+a.cost+callWith 4+y.cost+produce 1)

theorem run_ok (jobs : Finset (Fin n)) (p : CursorMap n) (k : ℕ) :
    (run z jobs p k).value = (z.run jobs p k).value ∧
      (run z jobs p k).cost ≤ (z.run jobs p k).cost := by
  obtain ⟨a,c⟩ := enter_ok jobs p k
  simp only [run,Survey.run,drain_ok z a,true_and]
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Pointer.Bounded
