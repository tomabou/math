import FastLDMI.Audit.PrivateBatch.Log
import FastLDMI.Execution.Subcall.Attempt

/-! # Changing only the response to each search

The new relation does not consult either a previous output or its clock.
The recording of the queried arguments is an observation, not a precondition.
-/

namespace FastLDMI.Audit.PrivateBatch
open Subcalls Numeric Numeric.Dynamic
noncomputable section

variable {A B C O U V X I : Type} {n : ℕ}


abbrev Program (O A B : Type) := A → B → List O → Tape → Prop

def Single (p : Program O A B) :=
  ∀ ⦃x y z i j l k⦄, p x y i l → p x z j k → y = z ∧ i = j ∧ l = k

structure Aligned (δ : O → ℕ) (p : Program O A B) (r : Routine A B) : Prop where
  forward : ∀ ⦃x y l⦄, r x y l → ∃ i k, p x y i k ∧ elapsed k + saved δ i = elapsed l
  backward : ∀ ⦃x y i k⦄, p x y i k → ∃ l, r x y l ∧ elapsed k + saved δ i = elapsed l
  single : Single p

theorem Aligned.exact {δ : O → ℕ} {p : Program O A B} {r : Routine A B}
    (a : Aligned δ p r) {op : Scaling.Task A B} (e : Exact op r) (x : A) (y : B) (t : ℕ) :
    op x y t ↔ ∃ i k, p x y i k ∧ elapsed k + saved δ i = t := by
  rw [e]
  constructor
  · rintro ⟨l,d,rfl⟩
    exact a.forward d
  · rintro ⟨i,k,d,rfl⟩
    exact a.backward d

structure Search (O A U V X : Type) where
  ask : A → ℕ × ℕ → Pulse U
  route : Route U V X
  respond : A → X → Book O (A × ℕ)

namespace Search
variable (s : Search O A U V X)

def tape (z : Session.Input A) (p : X) (l : Tape) : Tape :=
  eval (s.ask z.1 z.2) ++ units [.jump] ++ l ++ units [.jump] ++ (s.respond z.1 p).tape

def run : Program O (Session.Input A) (A × ℕ) := fun z y i k =>
  ∃ p l, s.route.run (s.ask z.1 z.2).val p l ∧ y = (s.respond z.1 p).val ∧
    i = (s.respond z.1 p).calls ∧ k = s.tape z p l

theorem elapsed_tape (z : Session.Input A) (p : X) (l : Tape) :
    elapsed (s.tape z p l) = (s.ask z.1 z.2).time+1+elapsed l+1+
      elapsed (s.respond z.1 p).tape := by
  simp only [tape,append,count_units,count_eval,List.length_cons,List.length_nil]

theorem single : Single s.run := by
  rintro z y y' i j l k ⟨p,l₀,a,h,b,u⟩ ⟨q,l₁,c,g,e,v⟩
  obtain ⟨rfl,rfl⟩ := s.route.single a c
  exact ⟨h.trans g.symm,b.trans e.symm,u.trans v.symm⟩

def replace (w : Session A U V X) (f : A → X → Book O (A × ℕ)) : Search O A U V X :=
  ⟨w.ask,w.route,f⟩

theorem compatible (w : Session A U V X) (f : A → X → Book O (A × ℕ))
    (δ : O → ℕ) (ok : ∀ x p, Correct δ (f x p) (w.respond x p)) :
    Aligned δ (replace w f).run w.run := by
  have eq (z : Session.Input A) (p : X) (l : Tape) :
      elapsed ((replace w f).tape z p l) + saved δ (f z.1 p).calls =
      elapsed (w.tape z p l) := by
    rw [elapsed_tape,Session.tape_cost,Nat.add_assoc]
    exact congrArg (_ + ·) (ok z.1 p).2
  constructor
  · rintro z y l ⟨p,l₀,h,rfl,rfl⟩
    exact ⟨_,_,⟨p,l₀,h,(ok z.1 p).1.symm,rfl,rfl⟩,eq z p l₀⟩
  · rintro z y i k ⟨p,l₀,h,rfl,rfl,rfl⟩
    exact ⟨_,⟨p,l₀,h,(ok z.1 p).1,rfl⟩,eq z p l₀⟩
  · exact single _

end Search

end
end FastLDMI.Audit.PrivateBatch
