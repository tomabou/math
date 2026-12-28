import GMP.Panels.Decoder.ForestRise
import GMP.Panels.Decoder.Transit

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


def baseline (q : Landing) : Run (Landing × Registers) :=
  Cost.bind (Decoder.lift q) fun a =>
  Cost.bind (frame transit ((a.1.2.1,a.2),a.1.1,a.1.2.2)) fun b =>
  let z := frame (fill addAt 0) ((b.2.1.1,b.1.1,b.2.1.2),b.2.1.1,b.1.2,b.2.2)
  ((z.1.1,z.1.2.2),z.2)

theorem baseline_checked : Checked Bit baseline := by
  certify_cost [lift_checked,transit_checked,add_checked]

theorem baseline_spec (tree : Encodes b₀ P.tree) (hT : EdgesOf P.T I)
    (hf : Bits f L) (R : Rep F s) :
    let z := baseline (p,b₀,I,L,s)
    z.1.1 = (p,b₀,I,L,s) ∧
      (∃ g, Bits g z.1.2 ∧ ∀ u, P.Sol f 1 u → P.Sol f 1 g) ∧
      z.2 ≤ 22+p*59 + 2*price (p+1) p := by
  obtain ⟨back,⟨a,x,rows⟩,tm⟩ := lift_spec tree hT hf R
  obtain ⟨same,⟨t,y,cols⟩,tt⟩ := transit_spec hT hf R
  obtain ⟨_,out,c⟩ := add_spec x y
  simp only [baseline,Cost.bind,frame,back,same]
  exact ⟨trivial,⟨_,out,fun _ => P.joined R rows cols⟩,by omega⟩

end GMP.Panels.Decoder

