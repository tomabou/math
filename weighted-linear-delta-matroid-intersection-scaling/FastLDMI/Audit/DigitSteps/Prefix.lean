import FastLDMI.Audit.DigitSteps.Events

/-! # The initial prefix of every scaling execution -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


open Driver
variable {X S : Type} {P : Routines X S m} {l : Log P}

/-- Local operations without halving and with no digit subcall. -/
def plain {A B : Type} {t : Task A B} (s : Script P t) : Bool :=
  match s with
  | .localOp p => free p
  | .first => false
  | .next => false
  | .seq a b => plain a && plain b
  | .save a => plain a
  | .loop c b => free c && plain b

theorem quietGuard (P : Routines X S m) {f : A → Bool}
    (c : Code f) (hc : free c = true) (x : A) : events (guardLog P c x) = [] := by
  unfold guardLog
  rw [events_append,events_embed,free_eval c hc]
  rfl

theorem plain_execute {t : Task A B} (s : Script P t) (h : plain s = true)
    {x : A} {y : B} (e : execute s x y l) : events l = [] := by
  induction s generalizing l with
  | localOp p =>
    rw [execute] at e
    rw [e.2,events_embed,free_eval p h]
  | first | next => contradiction
  | seq a b i j =>
    simp only [plain,Bool.and_eq_true] at h
    rw [execute] at e
    rcases e with ⟨_,_,_,u,v,rfl⟩
    rw [events_append,events_append,i h.1 u,j h.2 v]
    rfl
  | save a i =>
    rw [execute] at e
    rcases e with ⟨_,_,u,_,rfl⟩
    rw [events_append,i h u]
    rfl
  | loop c b i =>
    simp only [plain,Bool.and_eq_true] at h
    rw [execute] at e
    induction e with
    | stop => exact quietGuard _ _ h.1 _
    | step _ u _ ih =>
      rw [events_append,events_append,quietGuard _ _ h.1,i h.2 u,ih]
      rfl

def startup (P : Routines X S m) :=
  Script.seq (.seq (prepScript P) (placeScript P)) (bootScript P)

theorem startup_events {a : Arg X m} {u : Stage X S m}
    (e : execute (startup P) a u l) : events l = [.first] := by
  rw [startup,execute] at e
  rcases e with ⟨p,_,_,init,r,rfl⟩
  have h := plain_execute (.seq (prepScript P) (placeScript P)) rfl init
  simp only [bootScript,execute] at r
  rcases r with ⟨_,_,⟨_,_,_,⟨_,rfl⟩,⟨_,_,rfl⟩,rfl⟩,_,rfl⟩
  simp only [events_append,h,events_embed,free_eval (argumentCode X m) rfl]
  rfl

end FastLDMI.Scaling.DigitSteps
