import FastLDMI.Blocking.Pipe.Scalar.RouteBins
import FastLDMI.Audit.Closures.Lane

/-! Bounded bucket addresses. Stop each computation at the actual
allocated length. In particular the default branch of `Pointer.init`
need never be evaluated. The registration allowance covers an explicit
construction of the index list from its supplied size. -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Pointer.Bounded
open FastLDMI.Steps Control
open MM (Result Bound tabulate)
noncomputable section
variable {n k j : ℕ}

abbrev Tray (n k : ℕ) := Fin (k+1) → List (Fin n)

def Agrees (a : Tray n k) (b : Bins n) := ∀ i, a i = b i.val

def clear (n k : ℕ) :=
  let a := tabulate (Bound.given (k+1)) fun _ => Result.mk ([] : List (Fin n)) fetch1
  Result.mk a.value (arith1+callWith 1+a.cost+produce 1)

theorem clear_ok (n k : ℕ) :
    Agrees (clear n k).value (init n k).value ∧ (clear n k).cost = (init n k).cost := by
  refine ⟨?_,rfl⟩
  intro i
  simp only [init,clear,dif_pos i.isLt]

variable (jobs : Finset (Fin n)) (p : CursorMap n)

def post (old : Tray n k) : List (Fin n) → Evaluation (Tray n k)
  | [] => ⟨old,[.branch,.jump]⟩
  | i::l =>
    let r := post old l
    let c := p i
    if h : i ∈ jobs ∧ 0 < c ∧ c ≤ k then
      let j : Fin (k+1) := ⟨c,Nat.lt_succ_of_le h.2.2⟩
      let xs := r.value j
      ⟨Function.update r.value j (i::xs),[.branch,.load,.load] ++ r.events ++
        [.fetch,.fetch,.branch,.compare,.branch,.compare,.branch,
         .fetch,.allocate,.store,.store,.store,.jump]⟩
    else
      ⟨r.value,[.branch,.load,.load] ++ r.events ++
        [.fetch,.fetch,.branch,.compare,.branch,.compare,.branch,.jump]⟩

theorem post_ok {old : Tray n k} {q : Bins n} (b : Agrees old q) (l : List (Fin n)) :
    Agrees (post jobs p old l).value (load jobs p k q l).value ∧
      (post jobs p old l).events.length ≤ 2+l.length*16 := by
  induction l with
  | nil => exact ⟨b,le_rfl⟩
  | cons i l ih =>
    obtain ⟨a,c⟩ := ih
    by_cases h : i ∈ jobs ∧ 0 < p i ∧ p i ≤ k
    · simp only [post,load,dif_pos h,if_pos h,List.length_append,
        List.length_cons,List.length_nil]
      refine ⟨?_,by omega⟩
      intro j
      have t := a (⟨p i,Nat.lt_succ_of_le h.2.2⟩ : Fin (k+1))
      simp only [Function.update_apply,Fin.ext_iff]
      split <;> first | exact a _ | exact congrArg (i :: ·) t
    simp only [post,load,dif_neg h,if_neg h,List.length_append,
      List.length_cons,List.length_nil]
    exact ⟨a,by omega⟩

theorem load_floor (q : Bins n) (l : List (Fin n)) :
    4+l.length*24 ≤ (load jobs p k q l).cost := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [load,List.length_cons]
    split
    · change _ ≤ 3+11+(load jobs p k q l).cost+2+3+2+3+1+3+1
      omega
    change _ ≤ 3+11+(load jobs p k q l).cost+2+3+2+3
    omega

def enter (k : ℕ) : Result (Tray n k) :=
  let a := clear n k
  let r := Activation.Enumerate.descending n (n:=n) le_rfl []
  let t := post jobs p a.value r.value
  ⟨t.value,callWith 2+a.cost+callWith 5+r.events.length+t.events.length+produce 1⟩

theorem enter_ok (k : ℕ) :
    Agrees (enter jobs p k).value (enqueue jobs p k).value ∧
      (enter jobs p k).cost ≤ (enqueue jobs p k).cost := by
  obtain ⟨a,c⟩ := clear_ok n k
  obtain ⟨e,d⟩ := Activation.Enumerate.descending_ok (k:=n) (n:=n) le_rfl []
  simp [Lite.PeakAudit.headKeys] at e
  obtain ⟨m,t⟩ := post_ok jobs p a (List.finRange n)
  have u := load_floor (k:=k) jobs p (init n k).value (List.finRange n)
  rw [List.length_finRange] at t u
  simp only [enter,enqueue,c,e,d]
  exact ⟨m,by omega⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Pointer.Bounded
