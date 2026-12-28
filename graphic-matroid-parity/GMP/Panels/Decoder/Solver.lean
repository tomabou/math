import GMP.Panels.Decoder.Solved

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


abbrev Instance := (ℕ × Array Bool × Registers) × Edges × Edges

/-- One common forest, then at most two fundamental cycles or cuts
and at most one inhomogeneous solve. -/
def cofactor (q : Instance) : Run Registers :=
  Cost.bind (add q.1.1 1) fun n =>
  Cost.bind (frame Small.setup ((q.1,q.2.1),n,q.2.2)) fun s =>
  Cost.bind (frame locate
    ((s.1.2,s.1.1.2.2,s.2.1,s.2.2.2),s.1.1.1,s.1.1.2.1,s.2.2.1)) fun z =>
  Decoder.answer (((z.2.1.1,z.2.1.2.1,z.1.1,z.1.2.1,(z.2.1.2.2,z.1.2.2.2)),z.1.2.2.1),z.2.2)

theorem cofactor_checked : Checked Bit cofactor := by
  certify_cost [setup_checked,locate_checked,answer_checked]

def solverPrice (p : ℕ) := 8500*(p+1)*(Time.width (p+1)+1)

theorem cofactor_spec {J : Edges} (tree : Encodes b₀ P.tree) (hT : EdgesOf P.T I)
    (hD : EdgesOf P.D J) (hf : Bits f L) (a : P.Answer f u) :
    let r := cofactor ((p,b₀,L),I,J)
    (∃ v, Bits v r.1 ∧ P.Answer f v) ∧ r.2 ≤ solverPrice p := by
  obtain ⟨same,⟨F,R⟩,init⟩ := setup_spec hD
  obtain ⟨back,ok,tm⟩ := locate_spec tree R
  obtain ⟨out,c⟩ := answer_spec tree hT hD hf R a ok
  simp only [cofactor,Cost.bind,frame,add,same,back,Prod.mk.eta]
  refine ⟨out,?_⟩
  unfold price at init c
  unfold solverPrice
  ring_nf at init tm c ⊢
  omega

end GMP.Panels.Decoder
