import FastLDMI.Execution.Steps.Dispatch
import FastLDMI.Spoke.Budget

/-!
# Emitting steps for the extended first-contact driver

A continuation receives just the computed return value. An implementation
of the chosen branch suffices under the condition that selected it.
-/

namespace FastLDMI.Steps

open Spoke

variable {A B V : Type} {p : Evaluation A} {t : Tick A}
  {q : A → Evaluation B} {u : A → Tick B}

def Matches (p : Evaluation A) (t : Tick A) : Prop := p.Emits t.val t.time

theorem Matches.thenDo (a : Matches p t) (b : Matches (q t.val) (u t.val)) :
    Matches (p.compose q) (t >>= u) := by
  unfold Matches at *
  rw [Tick.bind_time,Tick.bind_val,Nat.add_right_comm]
  exact a.compose b

def guard (b : Bool) (l r : Unit → Evaluation A) :=
  Evaluation.cond ⟨b,[.load]⟩ l r

theorem select {b : Bool} {l r : Unit → Evaluation A} {f g : Unit → Tick A}
    (x : b = true → Matches (l ()) (f ())) (y : b = false → Matches (r ()) (g ())) :
    Matches (guard b l r) (Tick.flag b f g) := by
  unfold Matches Evaluation.Emits at *
  cases b
  · obtain ⟨v,w⟩ := y rfl
    simp [guard,Evaluation.cond,Tick.flag,v,w]
    omega
  · obtain ⟨v,w⟩ := x rfl
    simp [guard,Evaluation.cond,Tick.flag,v,w]
    omega

def dispatch (a : Option A) (l : Unit → Evaluation B) (r : A → Evaluation B) :
    Evaluation B :=
  let p := match a with | none => l () | some i => r i
  ⟨p.value,[.tag,.branch,.load] ++ p.events⟩

theorem dispatch_ok {a : Option A} {l : Unit → Evaluation B} {r : A → Evaluation B}
    {f : Unit → Tick B} {g : A → Tick B}
    (x : a = none → Matches (l ()) (f ())) (y : ∀ i, a = some i → Matches (r i) (g i)) :
    Matches (dispatch a l r) (Tick.peek a f g) := by
  unfold Matches Evaluation.Emits at *
  cases a with
  | none =>
    obtain ⟨v,w⟩ := x rfl
    simp [dispatch,Tick.peek,v,w]
    omega
  | some i =>
    obtain ⟨v,w⟩ := y i rfl
    simp [dispatch,Tick.peek,v,w]
    omega

def iterate (f : A → V → Evaluation A) (a : A) : List V → Evaluation A
  | [] => ⟨a,[.tag,.branch,.load]⟩
  | i::l =>
    let y := f a i
    let z := iterate f y.value l
    ⟨z.value,[.tag,.branch,.load,.load,.jump] ++ y.events ++ [.store,.jump] ++ z.events⟩

theorem iterate_ok {f : A → V → Evaluation A} {g : A → V → Tick A}
    (h : ∀ a i, Matches (f a i) (g a i)) (a : A) (l : List V) :
    Matches (iterate f a l) (Tick.each g a l) := by
  induction l generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨v,w⟩ := h a i
    obtain ⟨r,s⟩ := ih (g a i).val
    unfold Matches Evaluation.Emits
    simp only [iterate,Tick.each,v,r,w,s,List.length_append,List.length_cons,List.length_nil]
    exact ⟨trivial,by omega⟩

end FastLDMI.Steps
