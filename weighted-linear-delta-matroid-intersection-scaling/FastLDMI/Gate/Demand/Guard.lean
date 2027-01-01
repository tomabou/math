import FastLDMI.Gate.Plate
import FastLDMI.Execution.Subcall.Upper

/-! # Restricting the search entry and retaining its exact operands -/
open LDMI LDMI.Check
namespace FastLDMI.Gate.Demand
open Global Scaling Numeric Numeric.Dynamic Subcalls
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3700
set_option maxHeartbeats 300000

variable {I K : Type} {n m : ℕ} [DecidableEq I] [Field K] [DecidableEq K]
variable (c : Marked.Controller (Fin n) I K) (r : Cache.Rig (Fin n) I K m)
  (find : Cache.Rig.Exposed (Fin n) I K → Pulse (Marked.Answer (Fin n) I))
  (P : Cache.Rig.Exposed (Fin n) I K → Prop)

def guarded : Marked.Controller (Fin n) I K :=
  {c with side := {c.side with locate := r.locate (Gate.restrict P (Platter.procedure find))}}

/-- Decoding succeeds. Removing the domain assertion changes neither
the result nor the elapsed time of this particular call. -/
theorem located {x y t}
    (a : r.locate (Gate.restrict P (Platter.procedure find)) x y t) :
    r.locate (Platter.procedure find) x y t ∧
    ∃ v, (r.prepare x).val = some v ∧ P v ∧ y = (find v).val := by
  obtain ⟨o,j,k,⟨b,d⟩,⟨u,f,h⟩,z⟩ := a
  cases o with
  | none => exact False.elim f
  | some v =>
    obtain ⟨i,⟨w,p⟩,g⟩ := f
    exact ⟨⟨some v,j,k,⟨b,d⟩,⟨u,⟨i,w,g⟩,h⟩,z⟩,v,b.symm,p,w.1⟩

theorem respond_eq (α : I → ℤ) :
    Marked.respond (guarded c r find P) α = Marked.respond c α := rfl

theorem attempt (α : I → ℤ) (h : c.side.locate = r.locate (Platter.procedure find))
    {x y t} (a : Marked.attempt (guarded c r find P) α x y t) :
    Marked.attempt c α x y t ∧
    ∃ v, (r.prepare (Marked.ask x.1 x.2).val).val = some v ∧ P v ∧
      y = (Marked.respond c α x.1 (find v).val).val := by
  obtain ⟨p,j,b,u,k⟩ := a
  obtain ⟨d,v,e,w,rfl⟩ := located r find P b
  rw [respond_eq] at u k
  rw [← h] at d
  exact ⟨⟨_,j,d,u,k⟩,v,e,w,u⟩

end
end FastLDMI.Gate.Demand
