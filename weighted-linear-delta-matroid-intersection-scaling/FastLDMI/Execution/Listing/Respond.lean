import FastLDMI.Execution.Listing.Demand

/-! # Each request determines all its operands even on a failed trial -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Demand
open Subcalls.Session

variable {w : Subcalls.Session A U V X} {z : Input A} {y y' : A × ℕ}
  {k l : Script (Arg A U V X)} {t : Tape}

theorem Answered.single (a : Answered w z y l) (b : Answered w z y' k) :
    y = y' ∧ l = k := by
  obtain ⟨v,c,h,e⟩ := a
  obtain ⟨u,d,g,f⟩ := b
  obtain rfl := Option.some.inj (c.symm.trans d)
  exact ⟨h.trans g.symm,e.trans f.symm⟩

theorem Answered.forward (a : Answered w z y l) : w.run z y (project (read w) l) := by
  obtain ⟨v,d,h,e⟩ := a
  exact ⟨_,_,⟨v,d,rfl,rfl⟩,h,e.symm ▸ response_eq w z v⟩

theorem restore (a : w.run z y t) :
    ∃ l, Answered w z y l ∧ project (read w) l = t := by
  obtain ⟨p,l,⟨v,d,h,e⟩,g,q⟩ := a
  refine ⟨response w z v,⟨v,d,?_,rfl⟩,?_⟩
  · rw [g,h]
  · rw [q,h,e,response_eq]

end Demand

end
end FastLDMI.Listing
