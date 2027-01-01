import FastLDMI.Audit.Price.Keys

/-! # Exact physical arguments of first and subsequent digits -/

namespace FastLDMI.Audit.Price
open Scaling Scaling.Driver Scaling.DigitSteps Global
set_option maxHeartbeats 140000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3700

variable {K : Type} {m i : ℕ}
variable {P : Solver m i K} {l : Log P}
    {A B C : Type}

theorem split_key {t : Task A B} {r : Task B C} {a : Script P t} {b : Script P r}
    {x : A} {y : C} (e : execute (.seq a b) x y l) :
    ∃ z i j, execute a x z i ∧ execute b z y j ∧ keys l = keys i ++ keys j := by
  rw [Scaling.DigitSteps.execute] at e
  rcases e with ⟨z,i,j,u,v,rfl⟩
  refine ⟨z,i,j,u,v,?_⟩
  rw [keys_append,keys_append,keys_pass,List.append_nil]

theorem saved {t : Task A B} {a : Script P t}
    {x : A} {y : A × B} (e : execute (.save a) x y l) :
    ∃ z i, execute a x z i ∧ y.1 = x ∧ keys l = keys i := by
  rw [Scaling.DigitSteps.execute] at e
  rcases e with ⟨z,i,u,rfl,rfl⟩
  refine ⟨z,i,u,rfl,?_⟩
  rw [keys_append,keys_put,List.append_nil]

theorem local_key {f : A → B} {a : Code f} {x : A} {y : B}
    (e : execute (.localOp a) x y l) : keys l = [] ∧ y = f x := by
  rw [Scaling.DigitSteps.execute] at e
  rw [e.2,keys_embed]
  exact ⟨rfl,e.1.trans (eval_spec _ _).1⟩

theorem first_key {x : Arg (Dual.Instance i K) i} {y : Reply m i K}
    (e : execute .first x y l) : keys l = [.first x] := by
  rw [Scaling.DigitSteps.execute] at e
  rcases e with ⟨_,_,rfl⟩
  rfl

theorem next_key {x : Arg (Dual.Instance i K) i × Reply m i K} {y : Reply m i K}
    (e : execute .next x y l) : keys l = [.next x] := by
  rw [Scaling.DigitSteps.execute] at e
  rcases e with ⟨_,_,rfl⟩
  rfl

theorem keys_start {a : Arg (Dual.Instance i K) i} {u : Stage (Dual.Instance i K) (Reply m i K) i}
    (e : execute (startup P) a u l) : keys l = [.first (argument u.1)] := by
  unfold startup at e
  obtain ⟨_,_,_,init,b,v⟩ := split_key e
  have h := quiet (plain_execute (.seq (prepScript P) (placeScript P)) rfl init)
  unfold bootScript at b
  obtain ⟨_,_,inner,p,w⟩ := saved b
  obtain ⟨_,_,_,g,r,z⟩ := split_key inner
  obtain ⟨o,f⟩ := local_key g
  rw [v,h,w,z,o,first_key r,p,f,List.nil_append,List.nil_append]

theorem advance_key {f : A → A} {g : A → Arg (Dual.Instance i K) i × Reply m i K}
    {h : A × Reply m i K → A} (a : Code f) (b : Code g) (d : Code h)
    {u v : A}
    (e : execute (.seq (.seq (.localOp a) (.save (.seq (.localOp b) .next))) (.localOp d)) u v l) :
    keys l = [.next (g (f u))] := by
  obtain ⟨_,_,_,ab,last,z⟩ := split_key e
  obtain ⟨_,_,_,first,s,y⟩ := split_key ab
  obtain ⟨_,_,inner,_,w⟩ := saved s
  obtain ⟨_,_,_,mid,n,x⟩ := split_key inner
  rw [z,y,w,x,(local_key first).1,(local_key mid).1,next_key n,(local_key last).1,
    (local_key mid).2,(local_key first).2,List.append_nil,List.nil_append,List.nil_append]

theorem keys_step {u z : Stage (Dual.Instance i K) (Reply m i K) i}
    (e : execute (advanceScript P) u z l) : keys l = [.next (nextArg (advanceStage u))] :=
  advance_key (P:=P) (u:=u) (v:=z) (l:=l) (advanceStageCode (Dual.Instance i K) (Reply m i K) i)
    (nextArgCode (Dual.Instance i K) (Reply m i K) i)
    (forgetCode (Dual.Instance i K) (Reply m i K) i) e

end FastLDMI.Audit.Price
