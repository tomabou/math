import GMP.Panels.Decoder.Emit

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


abbrev Sheet := Landing × Edges

def generator (q : Sheet × ℕ) : Run (Sheet × Registers) :=
  branch (Cost.read q.1.1.2.1 q.2 false)
    (fun _ =>
      let z := frame emitCut
        ((q.1.1.2.1,q.1.1.2.2.2.1,q.1.2),((q.1.1.1,q.1.1.2.2.1),q.1.1.2.2.2.2),q.2)
      ((((z.1.2.1.1.1,z.1.1.1,z.1.2.1.1.2,z.1.1.2.1,z.1.2.1.2),z.1.1.2.2),z.1.2.2),z.2))
    (fun _ =>
      let z := frame emitCycle
        ((q.1.1.2.1,q.1.1.2.2.2.1,q.1.1.2.2.1),((q.1.1.1,q.1.2),q.1.1.2.2.2.2),q.2)
      ((((z.1.2.1.1.1,z.1.1.1,z.1.1.2.2,z.1.1.2.1,z.1.2.1.2),z.1.2.1.1.2),z.1.2.2),z.2))

theorem generator_checked : Checked Bit generator := by
  certify_cost [emitCut_checked,emitCycle_checked]

variable {J : Edges}

theorem generator_spec (tree : Encodes b₀ P.tree) (hT : EdgesOf P.T I) (hD : EdgesOf P.D J)
    (R : Rep F s) (on : P.eligible F x) :
    let z := generator (((p,b₀,I,L,s),J),x.val)
    z.1.1 = ((p,b₀,I,L,s),J) ∧ (∃ u, Bits u z.1.2 ∧ P.Generator F x u) ∧
      z.2 ≤ 24+p*42 + price (p+1) p := by
  cases h : P.tree x
  · obtain ⟨same,⟨u,out,c⟩,tm⟩ := emitCycle_spec hD R x
    simp only [generator,branch,Cost.read,tree.2 x,h,Option.getD_some,
      Bool.false_eq_true,ite_false,frame,same]
    exact ⟨trivial,⟨_,out,P.cycle_generator R on h c⟩,by omega⟩
  obtain ⟨same,out,tm⟩ := emitCut_spec hT R x
  simp only [generator,branch,Cost.read,tree.2 x,h,Option.getD_some,ite_true,frame,same]
  exact ⟨trivial,⟨_,out,P.cut_generator F on h⟩,by omega⟩

end GMP.Panels.Decoder

