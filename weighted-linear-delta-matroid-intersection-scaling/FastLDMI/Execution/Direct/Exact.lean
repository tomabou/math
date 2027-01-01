import FastLDMI.Execution.Direct.Routing

/-! # Erasing the numerical functions and bounds preserves the full straight-line derivation -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires.Direct
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

theorem exact_line (p : Line k A B) (x : A) (y : B) (l : Script X) :
    (erase p).Runs x y l ↔ p.Fires x y l := by
  induction p generalizing l with
  | keep | fst | snd | one | flag | param =>
    simp only [erase,Net.Runs,Line.Fires,Line.run,Option.some.injEq,Prod.mk.injEq]
    exact and_congr eq_comm eq_comm
  | domain => exact Line.fires_domain.symm
  | call p => exact Line.fires_call.symm
  | arith p =>
    simp only [erase,Net.Runs,Audit.ScalarMachine.prog_iff,exists_eq_left,
      Line.Fires,Line.run,Option.some.injEq,Prod.mk.injEq,numeric]
    exact and_congr eq_comm eq_comm
  | both a b f g => simp only [erase,Net.Runs,f,g,both_iff]
  | seq a b f g => simp only [erase,Net.Runs,f,g,seq_iff]
  | frame a p b f => simp only [erase,Net.Runs,f,frame_iff]

theorem exact_scalar {f : A → B} (p : Machine.Prog f) (x : A) :
    ∃! r : Steps.Evaluation B, Audit.ScalarMachine.runs (Audit.ScalarMachine.compile p) x r ∧
      (erase (Line.arith (k := k) p)).Runs x r.value (basic r.events) ∧
      r.value = f x ∧ r.events.length = p.time x := by
  obtain ⟨r,h,u⟩ := Audit.ScalarMachine.prog_total p x
  obtain ⟨v,t,_⟩ := Audit.ScalarMachine.prog_exact p x h
  refine ⟨r,⟨h,?_,v,t⟩,fun z g => u z g.1⟩
  rw [erase,Net.Runs]
  exact ⟨r,h,rfl,rfl⟩

end
end FastLDMI.Wires.Direct
