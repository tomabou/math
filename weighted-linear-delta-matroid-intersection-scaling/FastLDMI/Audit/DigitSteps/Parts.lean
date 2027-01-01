import FastLDMI.Audit.DigitSteps.Prefix

/-! # Composition rules for selected events -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


variable {X S : Type} {P : Routines X S m} {l : Log P}

theorem seq_events {t : Task A B} {r : Task B C} {a : Script P t} {b : Script P r}
    {x : A} {y : C} (e : execute (.seq a b) x y l) :
    ∃ z i j, execute a x z i ∧ execute b z y j ∧ events l = events i ++ events j := by
  rw [execute] at e
  rcases e with ⟨z,i,j,u,v,rfl⟩
  refine ⟨z,i,j,u,v,?_⟩
  rw [events_append,events_append]
  change (events i ++ []) ++ _ = _
  rw [List.append_nil]

theorem save_events {t : Task A B} {a : Script P t}
    {x : A} {y : A × B} (e : execute (.save a) x y l) :
    ∃ z i, execute a x z i ∧ events l = events i := by
  rw [execute] at e
  rcases e with ⟨z,i,u,_,rfl⟩
  refine ⟨z,i,u,?_⟩
  rw [events_append]
  exact List.append_nil _

theorem local_events {f : A → B} {a : Code f} {x : A} {y : B}
    (e : execute (.localOp a) x y l) : events l = divisions (eval a x).log := by
  rw [execute] at e
  rw [e.2,events_embed]

theorem next_events {x : Arg X m × S} {y : S}
    (e : execute .next x y l) : events l = [.next] := by
  rw [execute] at e
  rcases e with ⟨_,_,rfl⟩
  rfl

end FastLDMI.Scaling.DigitSteps
