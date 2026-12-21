import WLMI.Transfer.MoveTree
import WLMI.Language.InterpretAtom

/-! # Erasure preserves every result and every cost -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Twin
open Model
variable {K L X X' Y Y' Z Z' U U' : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {I : Link X X'} {J : Link Y Y'} {H : Link Z Z'} {G : Link U U'} {n : ℕ}

open Log

variable {R : K → L → Prop}

theorem asBool (x : Bool) : (same.repr (K:=K) x).flag = x := rfl

theorem asOption (x : Option X) :
    Value.ofOption (x.map (I.repr (K:=K))) = (opt I).repr x := by cases x <;> rfl

theorem asSum (x : X ⊕ Y) :
    ((sum I J).repr (K:=K) x).out = x.map I.repr J.repr := by cases x <;> rfl

theorem Program.erased {c : Cmd K X Y} {d : Cmd L X' Y'}
    (p : Program (base R) I J c d) (x : X) :
    (Tree.schedule (tree c) (I.repr (K:=K) x)).eval = paint J.repr (c.run x) := by
  induction p with
  | atom h =>
    simp only [tree,Tree.schedule,eval_pay,eval,h.erased,ticks_exact,Cmd.run,paint,
      addCost,Nat.add_zero]
  | seq _ _ ic ia =>
    simp only [tree,Tree.schedule,eval_bind,ic,paint,ia,Cmd.run,addCost]
  | pair _ _ ic ia =>
    simp only [tree,Tree.schedule,eval_bind,eval_pay,eval,ic,ia,paint,Cmd.run,addCost,
      Nat.add_zero,add_assoc]; rfl
  | branch _ _ _ ic ia ib =>
    simp only [tree,Tree.schedule,eval_bind,eval_pay,ic,paint,Cmd.run,asBool]
    split <;> simp only [ia,ib,paint,addCost,add_assoc]
  | @option _ _ I _ _ J _ _ H c _ _ _ _ _ _ _ _ ic ia ib =>
    simp only [tree,Tree.schedule,eval_bind,eval_pay,ic,paint,Cmd.run]
    cases (c.run x).1 with
    | none => simp only [show ((opt J).repr (K:=K) none).maybe = none from rfl,
        ia,paint,addCost,add_assoc]
    | some y =>
      rw [show ((opt J).repr (K:=K) (some y)).maybe = some (J.repr y) from rfl]
      have hb := ib (x,y)
      simp only [Twin.pair] at hb
      simp only [hb,paint,addCost,add_assoc]
  | @sum _ _ I _ _ J _ _ H _ _ G c _ _ _ _ _ _ _ _ ic ia ib =>
    simp only [tree,Tree.schedule,eval_bind,eval_pay,ic,paint,Cmd.run,asSum]
    cases (c.run x).1 with
    | inl y =>
      have ha := ia (x,y)
      simp only [Twin.pair] at ha
      simp only [Sum.map_inl,ha,paint,addCost,add_assoc]
    | inr z =>
      have hb := ib (x,z)
      simp only [Twin.pair] at hb
      simp only [Sum.map_inr,hb,paint,addCost,add_assoc]
  | @table _ _ I _ _ J n c _ _ ic =>
    simp only [tree,Tree.schedule,eval_bind,eval_fill,eval,Cmd.run,addCost,Nat.add_zero]
    have h (i : Fin n) :
        ((tree c).schedule (.prod (I.repr (K:=K) x) (.nat i.val))).eval =
        paint J.repr (c.run (x,i)) := ic (x,i)
    simp only [h]; rfl
  | @stream _ _ I _ _ J _ _ H n c _ _ a _ _ ic ia =>
    simp only [tree,Tree.schedule,eval_bind,eval_pay,eval_stream,eval,ic,Cmd.run,paint]
    rw [paint_stream (J.repr (K:=K)) H.repr (fun y => a.run (x,y)) _ ?_ n (c.run x).1]
    · simp only [paint,addCost,Nat.add_zero,add_assoc]; rfl
    · intro y
      have he := ia (x,y)
      simp only [Twin.pair] at he
      simp only [he,paint,addCost,Nat.add_zero]; rfl
  | @fold _ _ I _ _ J n c _ _ a _ _ ic ia =>
    simp only [tree,Tree.schedule,eval_pay,eval_fold,ic,Cmd.run]
    rw [paint_fold (J.repr (K:=K)) (fun i y => a.run (x,i,y)) _ ?_ (c.run x)]
    · rfl
    · intro i y
      exact ia (x,i,y)
  | @unwind _ _ I _ _ G _ _ J c _ _ a _ _ b _ _ ic ia ib =>
    simp only [tree,Tree.schedule,eval_bind,eval_pay,eval_unwind,ic,ia,Cmd.run,paint]
    have hs : ((stack G).repr (K:=K) (c.run x).1).items = (c.run x).1.map G.repr := rfl
    rw [hs,paint_unwind (J.repr (K:=K)) G.repr (fun u us y => b.run (x,u,us,y)) _ ?_
      (c.run x).1 (a.run x).1]
    · simp only [paint,addCost,add_assoc]
    · intro u us y
      exact ib (x,u,us,y)
  | @repeatUntil _ _ I _ _ J _ _ H n c _ _ a _ _ ic ia =>
    simp only [tree,Tree.schedule,eval_bind,eval_pay,eval_repeatLog,eval,ic,Cmd.run,paint]
    rw [paint_until (J.repr (K:=K)) H.repr (fun y => a.run (x,y)) _ ?_ n (c.run x).1]
    · simp only [paint,asOption,addCost,Nat.add_zero,add_assoc]
    · intro y
      have he := ia (x,y)
      simp only [Twin.pair] at he
      simp only [he,paint,asSum,addCost,Nat.add_zero]
  | alarm n _ ic =>
    simp only [tree,Tree.schedule,eval_bind,eval_pay,eval_watch,eval,ic,Cmd.run,paint]
    split <;> simp only [addCost,Nat.add_zero,← add_assoc] <;> rfl

end WLMI.Twin
