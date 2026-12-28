import GMP.Panels.Decoder.Traced
import GMP.Panels.Decoder.PairRows

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


def graphPair (q : ℕ × Array Bool × Array ℕ) : Run (Array Bool × Edges × Edges) :=
  Cost.bind (Cost.mul 2 q.1) fun n =>
  Cost.bind (frame Decoder.trace (q.1,n,q.2)) fun z =>
  Cost.bind (frame (fill forestAt (0,0)) (z.1,z.1,z.2.1.1.2.1,z.2.2)) fun v =>
  let r := frame (fill extraAt (0,0)) (v.2.2,v.1,v.2.1)
  ((r.1.2.1.1,r.1.1,r.1.2.2),r.2)

theorem graphPair_checked : Checked Bit graphPair := by
  certify_cost [trace_checked,forest_checked,extra_checked]

theorem graphPair_spec {S : Stroke p} {U : S.Timeline} {idx : Array ℕ}
    (tree : Encodes b₀ S.tree) (ord : U.order idx) :
    let z := graphPair (p,b₀,idx)
    z.1.1 = b₀ ∧ (∃ B : S.Pins, EdgesOf B.forest z.1.2.1 ∧ EdgesOf B.extra z.1.2.2) ∧
      z.2 ≤ 13+p*72 := by
  obtain ⟨back,out,tm⟩ := trace_spec tree ord
  obtain ⟨B,pins⟩ := Stroke.Timeline.assembled out
  obtain ⟨left,ok,c⟩ := forest_spec tree (B:=B) pins
  obtain ⟨right,yes,d⟩ := extra_spec tree (B:=B) pins
  simp only [graphPair,Cost.bind,Cost.mul,frame,back,left,right]
  exact ⟨trivial,⟨B,ok,yes⟩,by omega⟩

end GMP.Panels.Decoder

