import FastLDMI.Execution.Subcall.Code

/-! # Primitive and expression steps have strictly positive time -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

def Live (l : Tape) : Prop := ∀ a ∈ l, 0 < a.ticks

def Paid (f : Routine A B) : Prop := ∀ ⦃x y l⦄, f x y l → Live l

def Positive (f : A → Pulse B) : Prop := ∀ x, 0 < (f x).time

theorem Live.append {l r : Tape} (u : Live l) (v : Live r) : Live (l ++ r) := by
  intro a h
  exact (List.mem_append.mp h).elim (u a) (v a)

theorem live_units (l : List Steps.Event) : Live (units l) := by
  intro a h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  exact Nat.zero_lt_one

theorem live_number (z : Steps.Evaluation A) : Live (number z) := live_units _

theorem live_eval {p : Pulse A} (h : 0 < p.time) : Live (eval p) := by
  intro a v
  obtain rfl := List.mem_singleton.mp v
  exact h

theorem paid_direct {f : A → Pulse B} (h : Positive f) :
    Paid (direct f) := by
  rintro x y l ⟨_,e⟩
  rw [e]
  exact live_eval (h x)

theorem paid_accepted {f : A → Pulse (Option B)} (h : Positive f) :
    Paid (accepted f) := by
  rintro x y l ⟨_,e⟩
  rw [e]
  exact live_eval (h x)

theorem paid_load {p : Pulse U} {f : Routine A B} (v : 0 < p.time) (h : Paid f) :
    Paid (load p f) := by
  rintro x y l ⟨_,w,e⟩
  rw [e]
  exact ((live_eval v).append (live_units _)).append (h w)

end
end FastLDMI.Subcalls
