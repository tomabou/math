import GMP.Time.Search.Registry

/-!
# A linear-size operation journal

One constant-size record per successful mutation pins down the full
reference state as a function of the executable one. Reading back
that state is used only to prove refinement. Neither dispatcher runs
the reference program or evaluates the read-back function.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

abbrev Event := Bool × ℕ × ℕ × ℕ × ℕ
abbrev Journal := Array Event

def event (d : Plan) : Event := (d.lower,d.round,d.x,d.y,d.bud)

def interpretation {n m : ℕ} (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m)
    (t : State (Node n m) Bit) (e : Event) : State (Node n m) Bit :=
  let x := Names.decode n m e.2.2.1
  let y := Names.decode n m e.2.2.2.1
  if e.1 then (config A s).discover t e.2.1 x y (decide (e.2.2.2.2 ≠ 0))
  else (config A s).merge t e.2.1 x y

def Journal.view {n m : ℕ} (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m)
    (q : Journal) := q.toList.foldl (interpretation A s) (initial A s)

theorem append_event : Checked Bit (Cost.appendCell (Y := Event)) :=
  .appendCell (.scalar (.pair .bit (.pair .index (.pair .index (.pair .index .index)))))

def count (a : ℕ × ℕ) : Run ℕ :=
  branch (Cost.eq a.2 0) (fun _ => ret a.1) (fun _ => Cost.add a.1 1)

theorem count_checked : Expr Bit count := by certify_cost

theorem count_spec (i j : ℕ) :
    (count (i,j)).1 = i + (if j = 0 then 0 else 1) ∧ (count (i,j)).2 ≤ 3 := by
  by_cases h : j = 0 <;> simp [count,Cost.eq,branch,ret,Cost.add,h]

variable {n m k : ℕ} {x y : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {q : Journal}

theorem Action.replay (a : Action A s t k x y w d xs live) :
    interpretation A s t (event d) = w := by
  obtain ⟨rk,dx,dy⟩ := a.callInfo
  simp only [interpretation,event,rk,dx,dy,decode_num]
  cases a with
  | discover h both =>
    cases both
    · rfl
    · have nz : (lowerPlan A s t k x y true).bud ≠ 0 :=
        ne_of_gt (Names.positive ((config A s).make t x y ((config A s).pair y)).bud)
      rw [decide_eq_true nz]
      rfl
  | reuse _ found diff =>
    exact Config.reuse_eq diff found
  | insert _ found arm =>
    exact arm.merge found

theorem Action.view (a : Action A s t k x y w d xs live) (h : q.view A s = t) :
    Journal.view A s (q.push (event d)) = w := by
  rw [Journal.view,Array.toList_push,List.foldl_append]
  exact (show interpretation A s (q.view A s) (event d) = w by rw [h,a.replay])

end GMP.Search.Change
