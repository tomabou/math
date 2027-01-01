import FastLDMI.Execution.Boundary.Script

/-! # Recovering elapsed time from the executed instructions -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
variable {p : Bank m i K}
variable [Field K] [DecidableEq K]

def ticks (p : Bank m i K) : Line m i K → ℕ
  | .unit _ => 1
  | .method k => (run p k).time

def elapsed (p : Bank m i K) (t : Tape m i K) : ℕ := (t.map (ticks p)).sum

@[simp] theorem elapsed_nil (p : Bank m i K) : elapsed p [] = 0 := rfl

@[simp] theorem elapsed_cons (p : Bank m i K) (u : Line m i K) (t : Tape m i K) :
    elapsed p (u::t) = ticks p u + elapsed p t := rfl

@[simp] theorem elapsed_append (p : Bank m i K) (t s : Tape m i K) :
    elapsed p (t ++ s) = elapsed p t + elapsed p s := by
  simp [elapsed]

/-- Equivalence is simultaneous in the returned data and the clock. -/
structure Same (x : Script p A) (u : Pulse A) : Prop where
  val : x.value = u.val
  clock : elapsed p x.tape = u.time

namespace Same
open Script

theorem seq {u : Script p A} {v : Pulse A} {f : A → Script p B} {g : A → Pulse B}
    (a : Same u v) (b : ∀ j, Same (f j) (g j)) : Same (u >>= f) (v >>= g) := by
  change Same (Script.seq _ _) _
  constructor
  · change (f u.value).value = _
    rw [a.val]
    exact (b _).val
  · change elapsed p (u.tape ++ .unit .store :: (f u.value).tape) = _
    rw [a.val,elapsed_append,a.clock,elapsed_cons,(b _).clock,Pulse.bind_time,add_assoc]
    rfl

theorem invoke (k : Method m i K A) : Same (Script.invoke (p:=p) k) (run p k) := by
  exact ⟨rfl,Nat.add_zero _⟩

theorem branch (b : Bool) {l r : Unit → Script p A} {f g : Unit → Pulse A}
    (a : Same (l ()) (f ())) (c : Same (r ()) (g ())) :
    Same (choose b l r) (Pulse.test b f g) := by
  cases b <;> constructor
  · exact c.val
  · change 1 + (1 + elapsed p (r ()).tape) = 2 + (g ()).time
    rw [c.clock,← add_assoc]
  · exact a.val
  · change 1 + (1 + elapsed p (l ()).tape) = 2 + (f ()).time
    rw [a.clock,← add_assoc]

theorem view (b : A ⊕ B) {l : A → Script p C} {r : B → Script p C}
    {f : A → Pulse C} {g : B → Pulse C}
    (a : ∀ j, Same (l j) (f j)) (c : ∀ j, Same (r j) (g j)) :
    Same (Script.view b l r) (Pulse.view b f g) := by
  cases b with
  | inl j =>
    refine ⟨(a j).val,?_⟩
    change 1 + (1 + (1 + elapsed p (l j).tape)) = 3 + (f j).time
    rw [(a j).clock,← add_assoc,← add_assoc]
  | inr j =>
    refine ⟨(c j).val,?_⟩
    change 1 + (1 + (1 + elapsed p (r j).tape)) = 3 + (g j).time
    rw [(c j).clock,← add_assoc,← add_assoc]

end Same

end
end FastLDMI.Boundary
