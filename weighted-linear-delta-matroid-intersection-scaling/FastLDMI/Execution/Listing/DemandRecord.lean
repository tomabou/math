import FastLDMI.Execution.Listing.Batch

/-! # The list of operand commands from initialization to success -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Demand
open Subcalls.Trial
variable (w : Subcalls.Session A U V X) (d : Data (Fin n) I)

def body : Body A A where
  Arg := Arg A U V X
  act := read w
  run x y l := ∃ k, Batch w d x start y k ∧ l = startOps ++ k ++ successOps

theorem covers : Covers (body w d) (run w d) := by
  constructor
  · rintro x y l ⟨k,h,e⟩
    refine ⟨_,h.forward,?_⟩
    rw [e]
    change project (read w) (startOps ++ k ++ successOps) = _
    rw [project_append,project_append,startOps_eq,successOps_eq]
  · rintro x y t ⟨u,h,e⟩
    obtain ⟨k,a,g⟩ := reconstruct h
    refine ⟨startOps ++ k ++ successOps,⟨k,a,rfl⟩,?_⟩
    change project (read w) (startOps ++ k ++ successOps) = _
    rw [project_append,project_append,startOps_eq,successOps_eq,g,e]
  · rintro x y z l k ⟨p,h,e⟩ ⟨q,a,v⟩
    obtain ⟨d,f⟩ := h.single a
    exact ⟨d,by rw [e,v,f]⟩

end Demand

end
end FastLDMI.Listing
