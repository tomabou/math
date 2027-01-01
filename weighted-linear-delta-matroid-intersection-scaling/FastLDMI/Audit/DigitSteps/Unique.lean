import FastLDMI.Audit.DigitSteps.Correct

/-! # Determinacy of the entire nested log -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


variable {X S : Type} {P : Routines X S m}

def Single (r : Action P A B) :=
  ∀ {x y z u v}, r x y u → r x z v → y = z ∧ u = v

theorem single_during {f : A → Bool} {r : Action P A A} (c : Code f) (h : Single r) :
    Single (During c r) := by
  intro x y z u v a
  induction a generalizing z v with
  | stop x e =>
    intro b
    cases b with
    | stop => exact ⟨rfl,rfl⟩
    | step e' => simp [e] at e'
  | step e a _ ih =>
    intro b
    cases b with
    | stop _ e' => simp [e] at e'
    | step _ a' b' =>
      obtain ⟨rfl,rfl⟩ := h a a'
      obtain ⟨rfl,rfl⟩ := ih b'
      exact ⟨rfl,rfl⟩

theorem single {t : Task A B} (s : Script P t) (h : P.Deterministic) :
    Single (execute s) := by
  induction s with
  | localOp p =>
    rw [execute]
    rintro _ _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  | first =>
    rw [execute]
    rintro _ _ _ _ _ ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
    obtain ⟨rfl,rfl⟩ := h.1 a b
    exact ⟨rfl,rfl⟩
  | next =>
    rw [execute]
    rintro _ _ _ _ _ ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
    obtain ⟨rfl,rfl⟩ := h.2 a b
    exact ⟨rfl,rfl⟩
  | seq a b i j =>
    rw [execute]
    rintro _ _ _ _ _ ⟨_,_,_,e,f,rfl⟩ ⟨_,_,_,e',f',rfl⟩
    obtain ⟨rfl,rfl⟩ := i e e'
    obtain ⟨rfl,rfl⟩ := j f f'
    exact ⟨rfl,rfl⟩
  | save a i =>
    rw [execute]
    rintro _ _ _ _ _ ⟨_,_,e,rfl,rfl⟩ ⟨_,_,e',rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := i e e'
    exact ⟨rfl,rfl⟩
  | loop c b i =>
    rw [execute]
    exact single_during (r:=execute b) c i

theorem unique_log {t : Task A B} (s : Script P t) (h : P.Deterministic)
    {x : A} {y : B} {n : Nat} (e : t x y n) :
    ∃ l, execute s x y l ∧ ticks l = n ∧ ∀ u, execute s x y u → u = l := by
  obtain ⟨l,d,c⟩ := (script_iff s x y n).mp e
  exact ⟨l,d,c,fun _ f => (single s h f d).2⟩

end FastLDMI.Scaling.DigitSteps
