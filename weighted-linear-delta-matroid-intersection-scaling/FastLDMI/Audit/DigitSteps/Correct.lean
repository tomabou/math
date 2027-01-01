import FastLDMI.Audit.DigitSteps.Script

/-! # Both directions between operational traces and the scaling graph -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


variable {X S : Type} {P : Routines X S m}

theorem during_models {d : Task A A} {f : A → Bool} {r : Action P A A}
    (c : Code f) (h : Models d r) : Models (Task.Loop c d) (During c r) := by
  intro x y n
  constructor
  · intro a
    induction a with
    | stop x e =>
      exact ⟨_,.stop x ((eval_spec c x).1.trans e),ticks_guard P c x⟩
    | @step x y z u v e a _ ih =>
      obtain ⟨l,b,t⟩ := (h _ _ _).mp a
      obtain ⟨s,w,k⟩ := ih
      refine ⟨_,.step ((eval_spec c x).1.trans e) b w,?_⟩
      rw [ticks_append,ticks_append,ticks_guard,t,k]
  · rintro ⟨l,a,rfl⟩
    induction a with
    | stop x e =>
      rw [ticks_guard]
      exact .stop x ((eval_spec c x).1.symm.trans e)
    | @step x y z l s e a _ ih =>
      rw [ticks_append,ticks_append,ticks_guard]
      exact .step ((eval_spec c x).1.symm.trans e) ((h _ _ _).mpr ⟨l,a,rfl⟩) ih

theorem models {t : Task A B} (s : Script P t) : Models t (execute s) := by
  induction s with
  | localOp p =>
    intro x y n
    rw [code_iff,execute]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,⟨rfl,rfl⟩,ticks_embed P _⟩
    · rintro ⟨_,⟨rfl,rfl⟩,rfl⟩
      exact ⟨rfl,(ticks_embed P _).symm⟩
  | first =>
    intro x y n
    rw [execute]
    constructor
    · intro e
      exact ⟨_,⟨n,e,rfl⟩,rfl⟩
    · rintro ⟨_,⟨_,e,rfl⟩,rfl⟩
      exact e
  | next =>
    intro x y n
    rw [execute]
    constructor
    · intro e
      exact ⟨_,⟨n,e,rfl⟩,rfl⟩
    · rintro ⟨_,⟨_,e,rfl⟩,rfl⟩
      exact e
  | seq a b i j =>
    intro x z n
    rw [execute]
    constructor
    · rintro ⟨y,u,v,w,g,rfl⟩
      obtain ⟨r,h,rfl⟩ := (i _ _ _).mp w
      obtain ⟨q,k,rfl⟩ := (j _ _ _).mp g
      refine ⟨_,⟨y,r,q,h,k,rfl⟩,?_⟩
      rw [ticks_append,ticks_append]
      exact Nat.add_right_comm _ 1 _
    · rintro ⟨_,⟨y,r,q,h,k,rfl⟩,rfl⟩
      refine ⟨y,_,_,(i _ _ _).mpr ⟨r,h,rfl⟩,(j _ _ _).mpr ⟨q,k,rfl⟩,?_⟩
      rw [ticks_append,ticks_append]
      exact Nat.add_right_comm _ 1 _
  | save a i =>
    intro x z n
    rw [execute]
    constructor
    · rintro ⟨y,u,w,rfl,rfl⟩
      obtain ⟨r,h,rfl⟩ := (i _ _ _).mp w
      refine ⟨_,⟨y,r,h,rfl,rfl⟩,?_⟩
      exact ticks_append _ _
    · rintro ⟨_,⟨y,r,h,rfl,rfl⟩,rfl⟩
      exact ⟨y,_,(i _ _ _).mpr ⟨r,h,rfl⟩,rfl,ticks_append _ _⟩
  | loop c b i =>
    rw [execute]
    exact during_models c i

theorem script_iff {t : Task A B} (s : Script P t) (x : A) (y : B) (n : Nat) :
    t x y n ↔ ∃ l, execute s x y l ∧ ticks l = n :=
  models s x y n

theorem script_under {t : Task A B} (s : Script P t) (x : A) (y : B) (n : Nat) :
    t.Under x y n ↔ ∃ l, execute s x y l ∧ ticks l ≤ n := by
  constructor
  · rintro ⟨k,e,u⟩
    obtain ⟨l,b,rfl⟩ := (script_iff s x y k).mp e
    exact ⟨l,b,u⟩
  rintro ⟨l,b,h⟩
  exact ⟨_,(script_iff s x y _).mpr ⟨l,b,rfl⟩,h⟩

end FastLDMI.Scaling.DigitSteps
