import FastLDMI.Pulse.Rule
import FastLDMI.ScalingCode

/-! # Denotation of a deterministic procedure call

A procedure has an inductive execution relation. A call costs one dispatch
plus the time in the same execution that supplies the return value.
We totalize the denotation outside the domain of the procedure. There is
no program instruction testing termination. The correctness lemmas below
both require the caller to prove that a finite execution exists.
-/
namespace FastLDMI.Pulse
open Scaling
noncomputable section
variable {A B : Type} {p : Task A B} {x : A} {y : B} {n : ℕ}

private def returns (p : Task A B) (x : A) (r : MM.Result B) : Prop :=
  p x r.value r.cost

private def result (p : Task A B) (x : A) (fallback : B) : MM.Result B := by
  classical
  exact if h : ∃ r, returns p x r then h.choose else ⟨fallback,0⟩

def call (p : Task A B) (_ : p.Deterministic) (x : A) (fallback : B) : Pulse B :=
  invoke (result p x fallback)

theorem call_run (d : p.Deterministic) (fallback : B) (e : p x y n) :
    (call p d x fallback).val = y ∧ (call p d x fallback).time = 1+n := by
  have z : ∃ r, returns p x r := ⟨⟨y,n⟩,e⟩
  have w : returns p x (result p x fallback) := by
    rw [result,dif_pos z]
    exact z.choose_spec
  obtain ⟨a,b⟩ := d w e
  exact ⟨a,congrArg (1+·) b⟩

theorem call_under (d : p.Deterministic) (fallback : B) (e : p.Under x y n) :
    (call p d x fallback).Ensures (· = y) (1+n) := by
  obtain ⟨_,u,v⟩ := e
  obtain ⟨a,b⟩ := call_run (p := p) (x := x) d fallback u
  exact ⟨a,b.le.trans (Nat.add_le_add_left v _)⟩

end
end FastLDMI.Pulse

