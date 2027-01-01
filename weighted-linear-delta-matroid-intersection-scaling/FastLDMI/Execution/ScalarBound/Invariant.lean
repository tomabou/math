import FastLDMI.Execution.ScalarBound.Scripts

/-! # The final failed guard and every earlier guard satisfy the same bound -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

variable {P : Routines X S m}

theorem Secure.loop {f : A → Bool} {c : Code f} {t : Task A A} {p : Script P t}
    {x : A} (I : A → Prop) (hg : ∀ a, I a → Safe m b c a)
    (hp : ∀ a, I a → f a = true → Secure b p a)
    (step : ∀ ⦃a y k⦄, I a → f a = true → t a y k → I y) (h : I x) :
    Secure b (.loop c p) x := by
  intro y l e
  rw [execute] at e
  induction e with
  | stop a _ => exact guarded.guard (hg a h)
  | @step a y z u v f g _ r =>
    rw [(eval_spec c a).1] at f
    have k := step h f ((script_iff p a y _).mpr ⟨u,g,rfl⟩)
    exact ((guarded.guard (hg a h)).join (hp a h f g)).join (r k)

theorem Secure.local_seq {f : A → B} {a : Code f} {t : Task B C}
    {p : Script P t} {x : A} (h : Safe m b a x) (w : Secure b p (f x)) :
    Secure b (.seq (.localOp a) p) x := by
  refine (Secure.code h).seq ?_
  rintro _ _ ⟨rfl,_⟩
  exact w

end FastLDMI.Scaling.ScalarBound

