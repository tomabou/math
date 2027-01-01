import FastLDMI.Gate.View.Part

/-! # Every component selected by the view builder is admissible

The whole traversal is safe for any initial matrix. Admissibility of
a desk call depends on the ordering and geometry of the child and does
not inspect the accumulated contact table.
-/
open Matrix Finset LDMI Sum
namespace FastLDMI.Gate.View
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo Platter
open Platter.Concrete (erase)
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 4000
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {P : Input V K} {L : Matrix V V K} {X : Store V K}
    {h : V} {Y : Badge.Info V K} {z : V → Spoke.Cell V K}
    {M γ c t f g w : ℕ} {ε : ℝ} {l : List V} {d : Plan ε V K}
variable (s : Scene d M γ f t c g w P X L Y z)
include s

theorem stepped (π : V ≃ Fin d.axis.len) (u : h ∈ sons univ X.m) (y : Platter.State V K) :
    (step (erase d) π P.mate X z (d.high g X.m) h y).Live := by
  simp only [step,Flow.live_atom,Flow.live_test,bit,Pulse.read,equal,
    either_val,decide_eq_true_eq,ref_val]
  split
  · exact Flow.atom_live _
  rename_i skip
  simp only [Flow.live_atom,ref_val]
  obtain ⟨k,p⟩ := not_or.mp skip
  obtain ⟨a,b⟩ := (Platter.collect_ok d.axis X.m h).1
  exact attempted s π y p u k a b

theorem traversed (π : V ≃ Fin d.axis.len) (y : Platter.State V K)
    (p : l.toFinset ⊆ sons univ X.m) :
    (cycle (erase d) π P.mate X z (d.high g X.m) l y).Live := by
  apply Flow.roll_live
  intro i r
  exact stepped s π (p (List.mem_toFinset.mpr r))

theorem scene (A : Matrix V V K) : Safe (erase d) P.mate X A z g := by
  have C : (Pulse.mask d.axis fun _ => ref true).val = univ := by
    ext i
    simp [mask_val]
  have H : (Platter.Concrete.labels (erase d) g X.m).val = d.high g X.m :=
    (labels_ok d g X.m).1
  have L := (Slate.children_ok d.axis univ X.m).1.2
  have B : (Pulse.mask (erase d).axis fun _ => ref true).val = univ := C
  simp only [Safe,form,Flow.live_atom,ref_val,H,B]
  rw [Flow.live_bind]
  exact ⟨traversed s _ _ L.le,Flow.atom_live _⟩

end
end FastLDMI.Gate.View
