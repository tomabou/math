import GMP.Panels.Decoder.Generators
import GMP.Panels.Decoder.Pick

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


def baseVector (q : Sheet) : Run (Sheet × Registers) :=
  let z := frame baseline (q.2,q.1)
  (((z.1.2.1,z.1.1),z.1.2.2),z.2)

def useSecond (q : Sheet × ℕ) :=
  branch (Cost.lt q.2 q.1.1.1)
    (fun _ => generator q) (fun _ => baseVector q.1)

def answer (q : Sheet × ℕ × ℕ) : Run Registers :=
  branch (Cost.lt q.2.1 q.1.1.1)
    (fun _ =>
      Cost.bind (frame generator (q.2.2,q.1,q.2.1)) fun x =>
      Cost.bind (frame useSecond (x.2.2,x.2.1,x.1)) fun y =>
      let z := pick (y.2.1.1.1,y.2.1.1.2.2.2.1,y.1,y.2.2)
      (z.1.2,z.2))
    (fun _ =>
      let z := baseVector q.1
      (z.1.2,z.2))

theorem baseVector_checked : Checked Bit baseVector := by certify_cost [baseline_checked]

theorem useSecond_checked : Checked Bit useSecond := by
  certify_cost [baseVector_checked,generator_checked]

theorem answer_checked : Checked Bit Decoder.answer := by
  certify_cost [baseVector_checked,generator_checked,useSecond_checked,pick_checked]

variable {J : Edges}

theorem baseVector_spec (tree : Encodes b₀ P.tree) (hT : EdgesOf P.T I)
    (hf : Bits f L) (R : Rep F s) :
    let z := baseVector ((p,b₀,I,L,s),J)
    z.1.1 = ((p,b₀,I,L,s),J) ∧
      (∃ g, Bits g z.1.2 ∧ ∀ u, P.Sol f 1 u → P.Sol f 1 g) ∧
      z.2 ≤ 22+p*59 + 2*price (p+1) p := by
  obtain ⟨back,out,tm⟩ := baseline_spec tree hT hf R
  simp only [baseVector,frame,back]
  exact ⟨trivial,out,tm⟩

end GMP.Panels.Decoder

