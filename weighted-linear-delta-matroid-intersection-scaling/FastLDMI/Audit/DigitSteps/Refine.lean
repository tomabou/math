import FastLDMI.Audit.DigitSteps.Parts

/-! # One halving per actual refinement callback -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


open Driver
variable {X S : Type} {P : Routines X S m} {l : Log P}

theorem bind_free_right {f : A → B} {g : A × B → C} (a : Code f) (b : Code g)
    (x : A) (h : free b = true) :
    divisions (eval (.bind a b) x).log = divisions (eval a x).log := by
  rw [eval,divisions_append,divisions_append,free_eval b h]
  change (_ ++ []) ++ [] = _
  simp

theorem advance_division (u : Stage X S m) :
    divisions (eval (advanceStageCode X S m) u).log = [.half u.1.2.1] := by
  unfold advanceStageCode
  rw [bind_free_right _ _ _ rfl]
  rfl

theorem advance_layout {f : A → A} {g : A → Arg X m × S} {h : A × S → A}
    (a : Code f) (b : Code g) (d : Code h) (hb : free b = true) (hd : free d = true)
    {u v : A}
    (e : execute (.seq (.seq (.localOp a) (.save (.seq (.localOp b) .next))) (.localOp d)) u v l) :
    events l = divisions (eval a u).log ++ [.next] := by
  obtain ⟨_,_,_,ab,last,z⟩ := seq_events e
  obtain ⟨_,_,_,first,saved,y⟩ := seq_events ab
  obtain ⟨_,_,inner,w⟩ := save_events saved
  obtain ⟨_,_,_,mid,n,x⟩ := seq_events inner
  rw [z,y,w,x,local_events first,local_events mid,free_eval b hb,next_events n,
    local_events last,free_eval d hd,List.append_nil,List.nil_append]

set_option maxHeartbeats 27500 in
theorem advance_events {u v : Stage X S m}
    (e : execute (advanceScript P) u v l) : events l = [.half u.1.2.1,.next] := by
  have h := advance_layout (P:=P) (u:=u) (v:=v) (l:=l) (advanceStageCode X S m) (nextArgCode X S m) (forgetCode X S m)
    rfl rfl e
  rw [h,advance_division]
  rfl

/-- Reading the logged common places in most significant digit first order. -/
def rounds : Nat → List Event
  | 0 => []
  | k+1 => .half (power (k+1)) :: .next :: rounds k

theorem loop_events {u v : Stage X S m} {k : Nat}
    (e : During (refiningCode X S m) (execute (advanceScript P)) u v l)
    (h : u.1.2.1 = power k) : events l = rounds k := by
  induction e generalizing k with
  | stop u t =>
    have q := (eval_spec (refiningCode X S m) u).1.symm.trans t
    rw [quietGuard _ _ rfl]
    cases k with
    | zero => rfl
    | succ k =>
      simp only [refining,h,power_next,decide_eq_false_iff_not] at q
      have := power_pos k
      omega
  | @step u w z a b go r _ ih =>
    have q := (eval_spec (refiningCode X S m) u).1.symm.trans go
    cases k with
    | zero => simp [refining,h] at q
    | succ k =>
      have act := (script_iff (advanceScript P) u w _).mpr ⟨a,r,rfl⟩
      have h' : w.1.2.1 = power k := by
        rw [Shield.advance_preserves act]
        simp only [advanceStage,h,power_half]
      rw [events_append,events_append,quietGuard _ _ rfl,advance_events r,h,ih h']
      rfl

end FastLDMI.Scaling.DigitSteps
