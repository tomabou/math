import WLMI.Language.InterpretTree
import WLMI.Transfer.MoveAtom

/-! # Recurring control structures commute with the value representation -/
noncomputable section
namespace WLMI.Twin
open Model
variable {X Z : Type u} {Y V : Type v} {n : ℕ}

/-- Change only the representation of the result of a timed execution. -/
def paint (f : X → Y) (p : X × ℕ) := (f p.1,p.2)

theorem paint_add (f : X → Y) (p : X × ℕ) (t : ℕ) :
    addCost t (paint f p) = paint f (addCost t p) := rfl

theorem paint_stream (f : X → Y) (g : Z → V) (p : X → (Z × X) × ℕ) (q : Y → (V × Y) × ℕ)
    (h : ∀ x, q (f x) = paint (Prod.map g f) (p x)) (n : ℕ) (x : X) :
    streamRun q n (f x) = paint (fun a i => g (a i)) (streamRun p n x) := by
  induction n generalizing x with
  | zero => exact Prod.ext (funext fun i => i.elim0) rfl
  | succ n ih =>
    simp only [streamRun,h,paint,Prod.map,ih]
    refine Prod.ext ?_ rfl
    funext i
    cases i using Fin.cases <;> simp

theorem paint_fold (f : X → Y) (p : Fin n → X → X × ℕ) (q : Fin n → Y → Y × ℕ)
    (h : ∀ i x, q i (f x) = paint f (p i x)) (u : X × ℕ) (s : List (Fin n)) :
    foldRun q (paint f u) s = paint f (foldRun p u s) := by
  induction s with
  | nil => rfl
  | cons i is ih =>
    simp only [foldRun,List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [paint,h,addCost]

theorem paint_unwind (f : X → Y) (g : Z → V)
    (p : Z → List Z → X → X × ℕ) (q : V → List V → Y → Y × ℕ)
    (h : ∀ z zs x, q (g z) (zs.map g) (f x) = paint f (p z zs x)) (s : List Z) (x : X) :
    unwindRun q (s.map g) (f x) = paint f (unwindRun p s x) := by
  induction s generalizing x with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,unwindRun,h,paint,ih,addCost]

theorem paint_until (f : X → Y) (g : Z → V)
    (p : X → (X ⊕ Z) × ℕ) (q : Y → (Y ⊕ V) × ℕ)
    (h : ∀ x, q (f x) = paint (Sum.map f g) (p x)) (n : ℕ) (x : X) :
    loopRun q n (f x) = paint (Option.map g) (loopRun p n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [loopRun,h,paint]
    cases (p x).1 <;> simp [ih,addCost,paint]

end WLMI.Twin
end

/-! # Executing a command over a subfield gives the very same cost -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Twin
open Model
variable {F : Type u} {K : Type v}

open Log Value

theorem Tree.change_eval [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (g : F →+* K) (c : Tree) (x : Value F) :
    (c.schedule (Value.change g x)).eval = paint (Value.change g) (c.schedule x).eval := by
  induction c generalizing x with
  | atom u =>
    simp only [schedule,eval_pay,eval,Instruction.change_apply,paint,addCost]
  | seq c a ic ia =>
    simp only [schedule,eval_bind,ic,ia,paint,addCost]
  | pair c a ic ia =>
    simp only [schedule,eval_bind,eval_pay,eval,ic,ia,paint,addCost,Value.change]
  | branch c a b ic ia ib =>
    simp only [schedule,eval_bind,eval_pay,ic,paint,flag_change]
    split <;> simp only [ia,ib,paint,addCost]
  | option c a b ic ia ib =>
    simp only [schedule,eval_bind,eval_pay,ic,paint,maybe_change]
    cases (c.schedule x).eval.1.maybe with
    | none => simp only [Option.map_none,ia,paint,addCost]
    | some y =>
      have hb := ib (.prod x y)
      simp only [Value.change] at hb
      simp only [Option.map_some,hb,paint,addCost]
  | sum c a b ic ia ib =>
    simp only [schedule,eval_bind,eval_pay,ic,paint,out_change]
    cases (c.schedule x).eval.1.out with
    | inl y =>
      have ha := ia (.prod x y)
      simp only [Value.change] at ha
      simp only [Sum.map_inl,ha,paint,addCost]
    | inr y =>
      have hb := ib (.prod x y)
      simp only [Value.change] at hb
      simp only [Sum.map_inr,hb,paint,addCost]
  | table n c ic =>
    simp only [schedule,eval_bind,eval_fill,eval,addCost,Nat.add_zero]
    have h (i : Fin n) :
        (c.schedule (.prod (Value.change g x) (.nat i.val))).eval =
        paint (Value.change g) (c.schedule (.prod x (.nat i.val))).eval :=
      ic (.prod x (.nat i.val))
    simp only [h]; rfl
  | stream n c a ic ia =>
    simp only [schedule,eval_bind,eval_pay,eval_stream,eval,ic,paint]
    rw [paint_stream (Value.change g) (Value.change g)
      (fun y => (bind (a.schedule (.prod x y)) fun p => done (p.fst,p.snd)).eval)
      _ ?_ n (c.schedule x).eval.1]
    · simp only [eval_bind,eval,paint,addCost]; rfl
    · intro y
      have he := ia (.prod x y)
      simp only [Value.change] at he
      simp only [eval_bind,eval,he,paint,addCost,fst_change,snd_change]; rfl
  | fold n c a ic ia =>
    simp only [schedule,eval_pay,eval_fold,ic]
    rw [paint_fold (Value.change g)
      (fun i y => (a.schedule (.prod x (.prod (.nat i.val) y))).eval) _ ?_ (c.schedule x).eval]
    · rfl
    · intro i y
      exact ia (.prod x (.prod (.nat i.val) y))
  | unwind c a b ic ia ib =>
    simp only [schedule,eval_bind,eval_pay,eval_unwind,ic,ia,paint,items_change]
    rw [paint_unwind (Value.change g) (Value.change g)
      (fun u us y => (b.schedule (.prod x (.prod u (.prod (.stack us) y)))).eval) _ ?_
      (c.schedule x).eval.1.items (a.schedule x).eval.1]
    · simp only [paint,addCost]
    · intro u us y
      simpa only [Value.change,changeStack_eq] using ib (.prod x (.prod u (.prod (.stack us) y)))
  | repeatUntil n c a ic ia =>
    simp only [schedule,eval_bind,eval_pay,eval_repeatLog,eval,ic,paint]
    rw [paint_until (Value.change g) (Value.change g)
      (fun y => (bind (a.schedule (.prod x y)) fun p => done p.out).eval)
      _ ?_ n (c.schedule x).eval.1]
    · simp only [eval_bind,eval,paint,addCost,opt_change]
    · intro y
      have he := ia (.prod x y)
      simp only [Value.change] at he
      simp only [eval_bind,eval,he,paint,addCost,out_change]
  | alarm n c ic =>
    simp only [schedule,eval_bind,eval_pay,eval_watch,eval,ic,paint]
    split <;> simp only [addCost] <;> rfl

end WLMI.Twin
end
