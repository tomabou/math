import FastLDMI.Execution.Subcall.Route

/-! # One attempt uses both the query and the response -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

structure Session (A U V X : Type) where
  ask : A → ℕ × ℕ → Pulse U
  route : Route U V X
  respond : A → X → Pulse (A × ℕ)

namespace Session
variable (w : Session A U V X)

abbrev Input (A : Type) := A × ℕ × ℕ

def attempt : Task (Input A) (A × ℕ) := fun z y t =>
  let a := w.ask z.1 z.2
  ∃ p j, w.route.code a.val p j ∧ y = (w.respond z.1 p).val ∧
      t = a.time+1+j+1+(w.respond z.1 p).time

def tape (z : Input A) (p : X) (l : Tape) : Tape :=
  eval (w.ask z.1 z.2) ++ units [.jump] ++ l ++ units [.jump] ++ eval (w.respond z.1 p)

def run : Routine (Input A) (A × ℕ) := fun z y t =>
  ∃ p l, w.route.run (w.ask z.1 z.2).val p l ∧ y = (w.respond z.1 p).val ∧
    t = w.tape z p l

theorem tape_cost (z : Input A) (p : X) (l : Tape) :
    elapsed (w.tape z p l) = (w.ask z.1 z.2).time+1+elapsed l+1+(w.respond z.1 p).time := by
  simp only [tape,append,count_units,count_eval,List.length_cons,List.length_nil]

theorem single : Unique w.run := by
  rintro z y y' l l' ⟨p,i,a,h,b⟩ ⟨q,j,c,g,d⟩
  obtain ⟨rfl,rfl⟩ := w.route.single a c
  exact ⟨h.trans g.symm,b.trans d.symm⟩

theorem exact_run : Exact w.attempt w.run := by
  intro z y t
  constructor
  · rintro ⟨p,j,c,b,h⟩
    obtain ⟨l,g,f⟩ := (w.route.exact_run _ _ _).mp c
    exact ⟨_,⟨p,l,g,b,rfl⟩,by rw [tape_cost,h,f]⟩
  · rintro ⟨tape,⟨p,l,g,b,f⟩,h⟩
    exact ⟨p,elapsed l,(w.route.exact_run _ _ _).mpr ⟨l,g,rfl⟩,b,by rw [h,f,tape_cost]⟩

end Session

end
end FastLDMI.Subcalls
