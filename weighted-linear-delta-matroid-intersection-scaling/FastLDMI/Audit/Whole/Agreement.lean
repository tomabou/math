import FastLDMI.Audit.Whole.Integral

/-! # Pointwise substitution after an actual code execution -/

namespace FastLDMI.Whole
open Scaling.DigitSteps
set_option maxHeartbeats 230000

variable {A B C D E X S : Type} {m : ℕ} {P : Scaling.Routines X S m}


variable {K W : Type} {o : LDMI.Ops K W} {f : A → E × B} {g : E × C → D}

/-- It suffices to substitute the two middle programs at data returned
by a legal preprocessing execution. -/
theorem splice_agree (p : LDMI.Code o f) (q : LDMI.Code o g)
    (core : Route P B C) (r : Splice.Relation B C) (x : A)
    (e : ∀ a, p.Exec x a → ∀ z s, observe core a.value.2 z s ↔ r a.value.2 z s)
    (y : D) (t : ℕ) :
    observe (splice p q core) x y t ↔ Splice.exec p q r x y t := by
  rw [← splice_iff]
  obtain ⟨a,b,_⟩ := p.total x
  unfold Splice.exec
  rw [LDMI.Code.run_eq b]
  refine exists_congr fun z => exists_congr fun s => ?_
  exact and_congr_left fun _ => e a b z s

theorem read_exact {t : Scaling.Task (Scaling.Arg A m) B} (s : Scaling.Script P t)
    (a : Reduction.Signed.Slots A m) (h : a = Reduction.Signed.rational (payload a))
    (z : B) (u : ℕ) :
    observe (feed (script s)) a z u ↔ Reduction.Signed.view t a z u := by
  change observe (script s) (payload a) z u ↔ _
  rw [script_exact]
  exact ((Reduction.Signed.view_iff t (payload a) z u).symm).trans
    (by rw [← h])

end FastLDMI.Whole
