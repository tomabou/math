import FastLDMI.Audit.DigitSteps.Driver

/-! # Selecting halving and call events from completed traces -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


/-- A projection of the operation log, used only in proofs about the
specific scaling schedule. -/
inductive Event where
  | first
  | half (x : Int)
  | next
  deriving Repr, DecidableEq

def mark : Op → Option Event
  | .half x => some (.half x)
  | _ => none

def divisions (l : List Op) := l.filterMap mark

variable {X S : Type} {P : Routines X S m}

def event : Block P → Option Event
  | .unit o => mark o
  | .first _ _ _ _ => some .first
  | .next _ _ _ _ => some .next

def events (l : Log P) := l.filterMap event

theorem divisions_append (l r : List Op) :
    divisions (l ++ r) = divisions l ++ divisions r := List.filterMap_append

theorem events_append (l r : Log P) :
    events (l ++ r) = events l ++ events r := List.filterMap_append

theorem events_embed (P : Routines X S m) (l : List Op) :
    events (embed P l) = divisions l := by
  simp [events,embed,divisions,List.filterMap_map,Function.comp_def,event]

theorem Visits.no_divisions {Z : Type} {mode : Mode B Z} {p : Fin m → Local B}
    {is : List (Fin m)} {s z : Z} {l : List Op}
    (e : Visits mode p is s z l) (h : ∀ i, divisions (p i).log = []) :
    divisions l = [] := by
  induction e with
  | stop => rfl
  | next i s r ih =>
    rw [divisions_append,divisions_append,divisions_append,h,ih]
    cases mode <;> rfl

/-- Syntactic check that excludes the half instruction, including in
untaken paths and empty loops. -/
def free {A B : Type} {f : A → B} (p : Code f) : Bool :=
  match p with
  | .atom a => match a with | .half => false | _ => true
  | .pair a b => free a && free b
  | .seq a b => free a && free b
  | .bind a b => free a && free b
  | .cond c a b => free c && free a && free b
  | .table _ a => free a
  | .all _ a => free a

theorem free_eval {f : A → B} (p : Code f) (h : free p = true) (x : A) :
    divisions (eval p x).log = [] := by
  induction p with
  | atom a => cases a <;> first | rfl | contradiction
  | pair a b i j | seq a b i j | bind a b i j =>
    simp only [free,Bool.and_eq_true] at h
    simp only [eval,divisions_append,i h.1,j h.2]
    rfl
  | cond c a b i j k =>
    simp only [free,Bool.and_eq_true] at h
    simp only [eval,divisions_append,i h.1.1]
    split
    · rw [j h.1.2];rfl
    · rw [k h.2];rfl
  | table m a i =>
    simp only [eval,tabulate,packed,divisions_append]
    rw [(all_visits .tab _ _).no_divisions (fun j => i h (x,j))]
    rfl
  | all m a i =>
    simp only [eval,scan,divisions_append]
    rw [(all_visits .all _ _).no_divisions (fun j => i h (x,j))]
    rfl

end FastLDMI.Scaling.DigitSteps
