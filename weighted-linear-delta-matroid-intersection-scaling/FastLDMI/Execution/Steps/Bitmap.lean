import FastLDMI.Execution.Steps.Array

/-! The set result is the logical view of exactly the bits written by the loop. -/

open LDMI
namespace FastLDMI.Steps.Evaluation
open Scan.Machine.Code
variable {V : Type} [Fintype V]

omit [Fintype V] in
def bitmap (d : Axis V) (p : V → Evaluation Bool) : Evaluation (Finset V) :=
  letI := addressEq d
  let z := array d p
  ⟨d.bits z.value,z.events⟩

omit [Fintype V] in
theorem bitmap_view (d : Axis V) (p : V → Evaluation Bool) :
    letI := addressEq d
    d.encode (bitmap d p).value = (array d p).value ∧
      (bitmap d p).events = (array d p).events := by
  letI := addressEq d
  refine ⟨?_,rfl⟩
  funext i
  simp [Axis.encode,bitmap]

theorem bitmap_exact {p : V → Evaluation Bool} {g : V → Bool} {c : V → ℕ}
    (d : Axis V) (h : ∀ i, (p i).Emits (g i) (c i)) :
    (bitmap d p).Emits (Finset.univ.filter (fun i => g i)) (4 + visits c d.indices) := by
  letI := addressEq d
  obtain ⟨v,t⟩ := array_exact d h
  refine ⟨?_,t⟩
  ext i
  simp [bitmap,v]

end FastLDMI.Steps.Evaluation
