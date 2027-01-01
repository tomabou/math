import WLMI.Language.Model

/-!
A small-step interpretation of the costed syntax. `step` delays the rest of
the computation. In particular a counter can return on exhaustion without
evaluating the rest of an interrupted program.
-/

noncomputable section
namespace WLMI.Model

section
variable {X Y Z U : Type u} {n : ℕ}

inductive Log (X : Type u) where
  | done : X → Log X
  | step : (Unit → Log X) → Log X

namespace Log

def eval : Log X → X × ℕ
  | done x => (x,0)
  | step f => addCost 1 (eval (f ()))

def pay : ℕ → (Unit → Log X) → Log X
  | 0, f => f ()
  | n+1, f => step (fun _ => pay n f)

def bind : Log X → (X → Log Y) → Log Y
  | done x, g => g x
  | step f, g => step (fun _ => bind (f ()) g)

def watch : ℕ → Log X → Log (Option X)
  | _, done x => pay 3 fun _ => done (some x)
  | 0, step _ => pay 3 fun _ => done none
  | n+1, step f => pay 3 fun _ => watch n (f ())

theorem eval_pay (n : ℕ) (f : Unit → Log X) :
    eval (pay n f) = addCost n (eval (f ())) := by
  induction n with
  | zero => simp [pay, addCost]
  | succ n ih => simp [eval, pay, ih, addCost, add_assoc, add_left_comm]

theorem eval_bind (x : Log X) (f : X → Log Y) :
    eval (bind x f) = addCost (eval x).2 (eval (f (eval x).1)) := by
  induction x with
  | done x => simp [eval, bind, addCost]
  | step g ih => simp [eval, bind, ih, addCost, add_assoc]

theorem eval_watch (n : ℕ) (x : Log X) :
    eval (watch n x) = (if (eval x).2 ≤ n then some (eval x).1 else none,
      3 + 3 * min (eval x).2 n) := by
  induction n generalizing x with
  | zero => cases x <;> simp [watch, eval_pay, eval, addCost]
  | succ n ih =>
    cases x with
    | done => simp [watch, eval_pay, eval, addCost]
    | step f =>
      simp only [watch, eval_pay, ih, eval, addCost]
      congr 1
      · simp [Nat.add_comm 1]
      · omega

def fill : (n : ℕ) → (Fin n → Log Y) → Log (Fin n → Y)
  | 0, _ => pay 1 fun _ => done Fin.elim0
  | n+1, f => pay 3 fun _ =>
    bind (f 0) fun y =>
    bind (fill n (fun i => f i.succ)) fun a => done (Fin.cons y a)

theorem eval_fill (f : Fin n → Log Y) :
    eval (fill n f) = tableRun (fun i => eval (f i)) := by
  induction n with
  | zero =>
    simp only [fill, eval_pay, eval, addCost, tableRun]
    congr 1
    · funext i
      exact Fin.elim0 i
  | succ n ih =>
    simp only [fill, eval_pay, eval_bind, ih, eval, addCost, tableRun]
    congr 1
    · funext i
      cases i using Fin.cases <;> simp
    · rw [Fin.sum_univ_succ]
      omega

def stream (f : Y → Log (Z × Y)) : (n : ℕ) → Y → Log (Fin n → Z)
  | 0, _ => pay 1 fun _ => done Fin.elim0
  | n+1, y => pay 3 fun _ =>
    bind (f y) fun v =>
    bind (stream f n v.2) fun a => done (Fin.cons v.1 a)

theorem eval_stream (f : Y → Log (Z × Y)) (n : ℕ) (y : Y) :
    eval (stream f n y) = streamRun (fun u => eval (f u)) n y := by
  induction n generalizing y with
  | zero => simp [stream, streamRun, eval_pay, eval, addCost]
  | succ n ih =>
    simp [stream, streamRun, eval_pay, eval_bind, ih, eval, addCost, add_assoc, add_comm]

/-- Descend one index at a time. No list of indices is materialized.
The remaining iterations stay suspended if the enclosing alarm expires. -/
def countdown (f : Fin n → Y → Log Y) : (m : ℕ) → m ≤ n → Y → Log Y
  | 0, _, y => done y
  | m+1, h, y => pay 3 fun _ =>
    bind (f ⟨m,h⟩ y) (countdown f m (Nat.le_of_succ_le h))

theorem eval_countdown (f : Fin n → Y → Log Y) (m : ℕ) (h : m ≤ n) (x : Y × ℕ) :
    addCost x.2 (eval (countdown f m h x.1)) =
      foldRun (fun i y => eval (f (Fin.castLE h i) y)) x (List.finRange m) := by
  induction m generalizing x with
  | zero => simp [countdown,eval,addCost,foldRun]
  | succ m ih =>
    rw [List.finRange_succ_last,foldRun,List.foldr_append,List.foldr_map,
      List.foldr_cons,List.foldr_nil,countdown,eval_pay,eval_bind]
    have v := ih (Nat.le_of_succ_le h) (addCost (x.2+3) (eval (f ⟨m,h⟩ x.1)))
    simp only [foldRun,addCost,add_assoc] at v ⊢
    exact v

def fold (f : Fin n → Y → Log Y) (z : Log Y) : Log Y :=
  bind z (countdown f n le_rfl)

theorem eval_fold (f : Fin n → Y → Log Y) (z : Log Y) :
    eval (fold f z) = foldRun (fun i u => eval (f i u)) (eval z) (List.finRange n) := by
  rw [fold,eval_bind]
  exact eval_countdown f n le_rfl (eval z)

def unwind (f : U → List U → Y → Log Y) : List U → Y → Log Y
  | [], y => pay 1 fun _ => done y
  | u :: us, y => pay 3 fun _ =>
    bind (f u us y) fun z => unwind f us z

theorem eval_unwind (f : U → List U → Y → Log Y) (xs : List U) (y : Y) :
    eval (unwind f xs y) = unwindRun (fun u us v => eval (f u us v)) xs y := by
  induction xs generalizing y with
  | nil => simp [unwind, eval_pay, eval, unwindRun, addCost]
  | cons i is ih =>
    simp [unwind, eval_bind, eval_pay, ih, unwindRun, addCost, add_assoc, add_comm]

def repeatLog (f : Y → Log (Y ⊕ Z)) : ℕ → Y → Log (Option Z)
  | 0, _ => pay 1 fun _ => done none
  | n+1, y => pay 3 fun _ => bind (f y) fun v =>
    match v with
    | .inl z => repeatLog f n z
    | .inr z => pay 1 fun _ => done (some z)

theorem eval_repeatLog (f : Y → Log (Y ⊕ Z)) (n : ℕ) (y : Y) :
    eval (repeatLog f n y) = loopRun (fun u => eval (f u)) n y := by
  induction n generalizing y with
  | zero => simp [repeatLog, loopRun, eval_pay, eval, addCost]
  | succ n ih =>
    simp only [repeatLog, loopRun, eval_pay, eval_bind]
    cases (eval (f y)).1 <;> simp [ih, addCost, eval, eval_pay, add_assoc, add_comm, add_left_comm]

end Log
end

variable {K X Y Z U : Type} {n : ℕ} [Field K] [DecidableEq K]

open Log

def Cmd.schedule {X Y : Type} : Cmd K X Y → X → Log Y
  | @Cmd.atom _ _ _ _ _ f a, x => pay a.ticks fun _ => done (f x)
  | .seq c d, x => bind (c.schedule x) d.schedule
  | .pair c d, x => bind (c.schedule x) fun y =>
    bind (d.schedule x) fun z => pay 1 fun _ => done (y,z)
  | .branch c a b, x => bind (c.schedule x) fun t => pay 1 fun _ =>
    if t then a.schedule x else b.schedule x
  | .option c a b, x => bind (c.schedule x) fun t => pay 2 fun _ =>
    match t with
    | none => a.schedule x
    | some y => b.schedule (x,y)
  | .sum c a b, x => bind (c.schedule x) fun t => pay 2 fun _ =>
    match t with
    | .inl y => a.schedule (x,y)
    | .inr z => b.schedule (x,z)
  | .table n c, x => fill n (fun i => c.schedule (x,i))
  | .stream n init c, x => bind (init.schedule x) fun y => pay 1 fun _ =>
    Log.stream (fun v => c.schedule (x,v)) n y
  | .fold n init c, x => pay 1 fun _ =>
    Log.fold (n:=n) (fun i y => c.schedule (x,i,y)) (init.schedule x)
  | .unwind s init c, x => bind (s.schedule x) fun w =>
    bind (init.schedule x) fun y => pay 1 fun _ =>
    Log.unwind (fun u us v => c.schedule (x,u,us,v)) w y
  | .repeatUntil n init c, x => bind (init.schedule x) fun y => pay 1 fun _ =>
    repeatLog (fun v => c.schedule (x,v)) n y
  | .alarm fuel c, x => pay 2 fun _ => watch fuel (c.schedule x)

theorem Cmd.schedule_eq (c : Cmd K X Y) (x : X) : eval (c.schedule x) = c.run x := by
  induction c with
  | atom => simp [schedule, run, eval_pay, eval, addCost]
  | seq c d ic id => simp [schedule, run, eval_bind, ic, id]
  | pair c d ic id =>
    simp [schedule, run, eval_bind, eval_pay, eval, ic, id, addCost, add_assoc]
  | branch c a b ic ia ib =>
    simp only [schedule, run, eval_bind, eval_pay, ic]
    split <;> simp [ia, ib, addCost, add_assoc]
  | option c a b ic ia ib =>
    simp only [schedule, run, eval_bind, eval_pay, ic]
    cases (c.run x).1 <;> simp [ia, ib, addCost, add_assoc]
  | sum c a b ic ia ib =>
    simp only [schedule, run, eval_bind, eval_pay, ic]
    cases (c.run x).1 <;> simp [ia, ib, addCost, add_assoc]
  | table n c ic => simp [schedule, run, eval_fill, ic]
  | stream n init c ii ic =>
    simp [schedule, run, eval_bind, eval_pay, eval_stream, ii, ic, addCost, add_assoc]
  | fold n init c ii ic =>
    simp [schedule, run, eval_pay, eval_fold, ii, ic]
  | unwind s init c is ii ic =>
    simp [schedule, run, eval_bind, eval_pay, eval_unwind, is, ii, ic, addCost, add_assoc]
  | repeatUntil n init c ii ic =>
    simp [schedule, run, eval_bind, eval_pay, eval_repeatLog, ii, ic, addCost, add_assoc]
  | alarm fuel c ic =>
    simp [schedule, run, eval_pay, eval_watch, ic, addCost, ← add_assoc]

end WLMI.Model
