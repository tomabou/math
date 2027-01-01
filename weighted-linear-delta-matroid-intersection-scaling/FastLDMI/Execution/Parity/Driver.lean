import FastLDMI.Audit.DigitSteps.Optimizer

/-! # The marked fees actually passed to every digit callback -/

namespace FastLDMI.ParityAudit
open Scaling Scaling.Driver Scaling.DigitSteps

variable {A B C X S : Type} {m : ℕ} {p : Routines X S m}

def Fees (a : Arg X m) : Prop :=
  ∃ b : Fin m → ℤ, a.2.2 = marked b (fun _ => a.2.1)

theorem issued (w : Pending X m) : Fees (argument w) := ⟨fun i => (w.2.2 i).1,rfl⟩

def Checked : Block p → Prop
  | .unit _ => True
  | .first a _ _ _ => Fees a
  | .next a _ _ _ => Fees a.1

def Safe (l : Log p) : Prop := ∀ e ∈ l, Checked e

theorem Safe.append {l j : Log p} (a : Safe l) (b : Safe j) : Safe (l ++ j) :=
  fun e m => (List.mem_append.mp m).elim (a e) (b e)

theorem simple (p : Routines X S m) (l : List Op) : Safe (embed p l) := by
  intro e h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  trivial

def Issues {f : Task A B} (u : Script p f) : Prop :=
  ∀ ⦃x y l⦄, execute u x y l → Safe l

namespace Issues
variable {f : Task A B} {g : Task B C} {a : Script p f} {b : Script p g}

theorem atom {f : A → B} {a : Code f} : Issues (p:=p) (.localOp a) := by
  intro x y l h
  rw [execute] at h
  rw [h.2]
  exact simple p _

theorem seq (ha : Issues a) (hb : Issues b) : Issues (.seq a b) := by
  intro x y l h
  rw [execute] at h
  obtain ⟨_,_,_,r,s,rfl⟩ := h
  exact ((ha r).append (simple p [.pass])).append (hb s)

theorem save (ha : Issues a) : Issues (.save a) := by
  intro x y l h
  rw [execute] at h
  obtain ⟨_,_,r,_,rfl⟩ := h
  exact (ha r).append (simple p [.writeLeft,.writeRight])

theorem loop {f : Task A A} {g : A → Bool} {c : Code g} {s : Script p f}
    (hs : Issues s) : Issues (.loop c s) := by
  intro x y l h
  have guard (x : A) : Safe (guardLog p c x) :=
    (simple p (eval c x).log).append (simple p [.loopTest (eval c x).value])
  rw [execute] at h
  induction h with
  | stop x _ => exact guard x
  | step _ r _ ih => exact ((guard _).append (hs r)).append ih

theorem first (p : Routines X S m) :
    Issues (.seq (.localOp (argumentCode X m)) (.first (r:=p))) := by
  intro x y l h
  simp only [execute] at h
  obtain ⟨a,_,_,⟨e,rfl⟩,⟨t,r,rfl⟩,rfl⟩ := h
  apply ((simple p _).append (simple p [.pass])).append
  intro b hb
  rw [List.mem_singleton.mp hb]
  change Fees a
  rw [e,(eval_spec _ _).1]
  exact issued _

theorem next (p : Routines X S m) :
    Issues (.seq (.localOp (nextArgCode X S m)) (.next (r:=p))) := by
  intro x y l h
  simp only [execute] at h
  obtain ⟨a,_,_,⟨e,rfl⟩,⟨t,r,rfl⟩,rfl⟩ := h
  apply ((simple p _).append (simple p [.pass])).append
  intro b hb
  rw [List.mem_singleton.mp hb]
  change Fees a.1
  rw [e,(eval_spec _ _).1]
  exact issued _

theorem program (p : Routines X S m) : Issues (Driver.program p) := by
  unfold Driver.program prepScript placeScript bootScript advanceScript
  exact seq (seq (seq (seq (seq (save (seq atom (loop atom))) atom)
    (seq (save (seq atom (loop atom))) atom)) (save (first p)))
    (loop (seq (seq atom (save (next p))) atom))) atom

theorem optimizer (p : Routines X (Answer m S) m) : Issues (Driver.optimizer p) :=
  seq (program p) atom

end Issues
end FastLDMI.ParityAudit
