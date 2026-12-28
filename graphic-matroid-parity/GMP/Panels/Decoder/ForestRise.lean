import GMP.Panels.Decoder.ArrValues

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


abbrev Landing := ℕ × Array Bool × Edges × Registers × Store

/-- Restrict the right hand side to the chords. Read back a row
of the solution by taking gradients of the forest potential. -/
def lift (q : Landing) : Run (Landing × Registers) :=
  Cost.bind (frame (fill chordAt 0)
    ((q.1,q.2.2.1,q.2.2.2.2),q.1,q.2.1,q.2.2.2.1)) fun z =>
  Cost.bind (frame Small.potential
    ((z.1.1,z.2.1,z.1.2.1),z.1.2.2,z.2.2)) fun r =>
  let m := frame (fill riseAt 0) ((r.1.1,r.1.2.1,r.2.1.1),r.1.1,r.1.2.2,r.2.2)
  (((m.1.1.1,m.1.1.2.1.1,m.1.2.1.1,m.1.1.2.1.2,m.1.1.2.2),m.1.2.2),m.2)

theorem lift_checked : Checked Bit Decoder.lift := by
  certify_cost [chord_checked,potential_checked,rise_checked]

theorem lift_spec (tree : Encodes b₀ P.tree) (hT : EdgesOf P.T I)
    (hf : Bits f L) (R : Rep F s) :
    let z := Decoder.lift (p,b₀,I,L,s)
    z.1.1 = (p,b₀,I,L,s) ∧
      (∃ a, Bits (grad P.T a) z.1.2 ∧ Potential F (P.chord f) a) ∧
      z.2 ≤ 8+p*26 + price (p+1) p := by
  obtain ⟨back,x,tm⟩ := chord_spec tree hf
  obtain ⟨same,⟨a,y,ans⟩,tt⟩ := potential_spec R x
  obtain ⟨left,out,c⟩ := rise_spec hT y
  simp only [Decoder.lift,Cost.bind,frame,back,same,left]
  exact ⟨trivial,⟨a,out,ans⟩,by omega⟩

end GMP.Panels.Decoder

