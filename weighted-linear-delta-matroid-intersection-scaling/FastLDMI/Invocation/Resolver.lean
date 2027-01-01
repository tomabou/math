import FastLDMI.Pulse.Task

/-! # A parameter for deterministic, possibly partial calls -/

namespace FastLDMI.Invocation
open Scaling
noncomputable section

/-- The only requirement on the interpretation of a subcall is what
it must do whenever the task returns. There is no condition of any
kind on the value or elapsed time outside the termination domain. -/
structure Resolver where
  execute {A B : Type} (p : Task A B) (_ : p.Deterministic) (x : A) (fallback : B) : Pulse B
  agrees {A B : Type} {p : Task A B} {x : A} {y : B} {n : ℕ}
      (d : p.Deterministic) (fallback : B) (e : p x y n) :
    (execute p d x fallback).val = y ∧ (execute p d x fallback).time = 1+n

def standard : Resolver where
  execute := Pulse.call
  agrees := Pulse.call_run

theorem standard_eq {A B : Type} (p : Task A B) (d : p.Deterministic) (x : A) (fallback : B) :
    standard.execute p d x fallback = Pulse.call p d x fallback := rfl

variable {A B : Type} {p : Task A B} {x : A} {y : B} {n : ℕ}

theorem forced (f g : Resolver) (d : p.Deterministic) (h : p x y n) (a b : B) :
    f.execute p d x a = g.execute p d x b := by
  obtain ⟨r,s⟩ := f.agrees (p:=p) (x:=x) d a h
  obtain ⟨u,v⟩ := g.agrees (p:=p) (x:=x) d b h
  have same (q r : Pulse B) (a : q.val = r.val) (b : q.time = r.time) : q = r := by
    cases q
    cases r
    rename_i x t y s
    change x = y at a
    change t = s at b
    subst y s
    rfl
  exact same _ _ (r.trans u.symm) (s.trans v.symm)

end
end FastLDMI.Invocation
