import FastLDMI.Execution.Listing.Argument

/-! # Reconstructing a correct invocation from every reachable receipt -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
  {j : CallTree.Job} {t : Tape}

def Called (s : Slot) (j : CallTree.Job) (t : Tape) :=
  ∃ u, s.Exec j u ∧ s.transcript u = t

theorem lookup (r : b.Receipt j t) :
    ∃ z, Called (atLabel b z) j t := by
  obtain ⟨s,e,d⟩ := r
  obtain ⟨z,v⟩ := locate b e
  obtain ⟨u,h,a⟩ := (covers _).backward d
  refine ⟨z,?_⟩
  rw [v]
  exact ⟨u,⟨j.arg,j.effect.result,rfl,h⟩,a⟩

theorem receipt_iff : b.Receipt j t ↔ ∃ z, Called (atLabel b z) j t := by
  constructor
  · exact lookup
  · rintro ⟨z,u,h,e⟩
    rw [← e]
    exact h.receipt (address b z)

theorem service (b : Book p) (g : CallTree.Service p j.op) :
    ∃ z, ∃! u, (atLabel b z).Exec j u := by
  obtain ⟨_,r⟩ := b.receipt j g
  obtain ⟨z,u,h,_⟩ := lookup r
  exact ⟨z,u,h,fun _ e => e.unique h⟩

end
end FastLDMI.Listing
