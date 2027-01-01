import FastLDMI.Execution.Subcall.Tape

/-! # Decoding a request and invoking the compressed search -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

/-- A failed decode has no successful exit. A successful one passes
the decoded argument to an actual time-monad computation. -/
structure Route (U V X : Type) where
  prepare : U → Pulse (Option V)
  search : V → Pulse X

namespace Route
variable (r : Route U V X)

def code : Task U X := fun z =>
  Action.chain (Action.calcOn (r.prepare z)) fun y =>
    Action.decode y fun w => Action.invoke (Platter.procedure r.search) (Pulse.ref w)

def tape (u : U) (v : V) : Tape :=
  eval (r.prepare u) ++ units [.store,.tag,.branch,.load] ++
  eval (Pulse.ref v) ++ units [.jump] ++ eval (r.search v) ++ units [.jump]

def run : Routine U X := fun u x l =>
  ∃ v, (r.prepare u).val = some v ∧ x = (r.search v).val ∧ l = r.tape u v

theorem tape_cost (u : U) (v : V) :
    elapsed (r.tape u v) = (r.prepare u).time + 1 +
      (3 + ((Pulse.ref v).time + 1 + (r.search v).time + 1)) := by
  simp only [tape,append,count_units,count_eval,List.length_cons,List.length_nil]
  omega

theorem single : Unique r.run := by
  rintro u x y l k ⟨v,a,h,e⟩ ⟨w,b,g,f⟩
  obtain rfl := Option.some.inj (a.symm.trans b)
  exact ⟨h.trans g.symm,e.trans f.symm⟩

theorem exact_run : Exact r.code r.run := by
  intro u y t
  constructor
  · rintro ⟨o,j,k,⟨a,b⟩,⟨m,f,h⟩,z⟩
    cases o with
    | none => exact False.elim f
    | some v =>
      obtain ⟨i,⟨d,e⟩,g⟩ := f
      refine ⟨_,⟨v,a.symm,d,rfl⟩,?_⟩
      rw [tape_cost,z,b,h,g,e]
      rfl
  · rintro ⟨l,⟨v,a,b,h⟩,e⟩
    rw [e,h,tape_cost]
    exact ⟨some v,_,_,⟨a.symm,rfl⟩,⟨_,⟨_,⟨b,rfl⟩,rfl⟩,rfl⟩,rfl⟩

end Route

end
end FastLDMI.Subcalls
