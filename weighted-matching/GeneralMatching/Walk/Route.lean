import GeneralMatching.Walk.Act

/-! 予約時刻と現時刻を分け、無効な予約では時計を動かさない。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section
variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l : List ℕ}
variable {E : Context} {X : State} {M N : World} {D : Change} {B : Site} {book : Log}


def route (E : Context) (X : State) (τ : ℝ) (e : ℕ) (p : ℕ × ℕ) : Driver.Next :=
  if decide (p.1 = p.2) then discard E X e
  else act E (atTime X τ) e p.1 p.2

def follow (E : Context) (X : State) (τ : ℝ) (e : ℕ) :=
  route E X τ e (tips E X e)

def choose (E : Context) (X : State) (x : Notice) :=
  x.2.elim (fun i => expand E (atTime X x.1) i) (follow E X x.1)

def step (z : Input) := (earliest z.2).elim (.inl z.2) (choose z.1 z.2)

namespace P
open WM.Machine WM.Machine.Code

abbrev Signal := Input × ℝ × ℕ

def atTime : Code ℝ (fun x : State × ℝ => Walk.atTime x.1 x.2) :=
  (arg.snd.pair arg.fst.fst.snd).pair arg.fst.snd

def route : Code ℝ (fun x : Signal × ℕ × ℕ =>
    Walk.route x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2) :=
  let E := arg.fst.fst.fst
  let X := arg.fst.fst.snd
  let e := arg.fst.snd.snd
  let Y := (X.pair arg.fst.snd.fst).seq atTime
  branch (arg.snd.fst.binary arg.snd.snd .eqI)
    ((arg.fst.fst.pair e).seq discard)
    (((E.pair Y).pair (e.pair arg.snd)).seq act)

def follow : Code ℝ (fun x : Signal => Walk.follow x.1.1 x.1.2 x.2.1 x.2.2) :=
  (arg.pair ((arg.fst.pair arg.snd.snd).seq tips)).seq route

def choose : Code ℝ (fun x : Input × Notice => Walk.choose x.1.1 x.1.2 x.2) :=
  let Y := (arg.fst.fst.snd.pair arg.fst.snd.fst).seq atTime
  caseSum arg.snd.snd
    (((arg.fst.fst.fst.pair Y).pair arg.snd).seq expand)
    ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq follow)

def step : Code ℝ Walk.step :=
  caseOpt (arg.snd.seq earliest) arg.snd.inl choose

theorem atTime_time (X : State) (τ : ℝ) : atTime.time (X,τ) ≤ 25 := by
  unfold atTime; scalar_time; omega

theorem route_time (E : Context) (X : State) (τ : ℝ) (e : ℕ) (p : ℕ × ℕ) :
    route.time (((E,X),τ,e),p) ≤
      (if p.1 = p.2 then discard.time ((E,X),e)
       else act.time ((E,Walk.atTime X τ),e,p.1,p.2)) + 100 := by
  have := atTime_time X τ
  obtain ⟨i,j⟩ := p
  unfold route; rw [time_branch]; simp only [decide_eq_true_eq]
  split <;> scalar_time <;> omega

theorem follow_time (E : Context) (X : State) (τ : ℝ) (e : ℕ) :
    follow.time ((E,X),τ,e) ≤
      route.time (((E,X),τ,e),Walk.tips E X e) + 900*square E.1.1 + 30 := by
  have := tips_time E X e
  unfold follow; scalar_time; omega

theorem choose_time (E : Context) (X : State) (τ : ℝ) (k : ℕ ⊕ ℕ) :
    choose.time ((E,X),τ,k) ≤
      k.elim (fun i => expand.time ((E,Walk.atTime X τ),i))
        (fun e => follow.time ((E,X),τ,e)) + 80 := by
  have := atTime_time X τ
  unfold choose; scalar_time
  cases k <;> simp only [Sum.elim] <;> omega

theorem step_time {E : Context} {X : State} {x : Notice} (eq : Walk.earliest X = some x) :
    step.time (E,X) ≤ choose.time ((E,X),x) + 140 := by
  have := earliest_time X
  unfold step; scalar_time; rw [eq]; simp only [Option.elim]; omega

end P
end
end GM.Walk
