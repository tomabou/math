import GMP.Panels.Decoder.ScalarProduct
import GMP.Panels.Decoder.ArrValues

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


abbrev Trio := ℕ × Registers × Registers × Registers

/-- Test a generator for the last equation. When it fails, use
its scalar product to correct the second candidate. -/
def pick (q : Trio) : Run (Registers × Registers) :=
  Cost.bind (frame dot ((q.1,q.2.2.2),q.1,q.2.1,q.2.2.1)) fun r =>
  branch (isZero r.2.2)
    (fun _ => ret r.2.1)
    (fun _ =>
      Cost.bind (frame dot ((r.1.1,r.2.1.2),r.1.1,r.2.1.1,r.1.2)) fun t =>
      branch (isZero t.2.2)
        (fun _ => ret t.2.1)
        (fun _ =>
          let z := frame (fill addAt 0) (t.2.1.1,t.1.1,t.2.1.2,t.1.2)
          ((z.1.1,z.1.2.2),z.2)))

theorem pick_checked : Checked Bit pick := by
  certify_cost [dot_checked,add_checked]

theorem pick_spec (hf : Bits f L) (hu : Bits u M) (ht : Bits t N) :
    let z := pick (p,L,M,N)
    z.1.1 = L ∧ Bits (Fragment.choose f u t) z.1.2 ∧ z.2 ≤ 11+p*33 := by
  obtain ⟨back,tm⟩ := dot_spec hf hu
  simp only [pick,Cost.bind,frame,back,branch,isZero,ret,Fragment.choose]
  by_cases yes : Fragment.score f u = 0
  · simp only [yes,decide_true,ite_true]
    exact ⟨trivial,hu,by omega⟩
  obtain ⟨same,tt⟩ := dot_spec hf ht
  simp only [yes,decide_false,Bool.false_eq_true,ite_false,same,Fragment.tweak]
  by_cases on : Fragment.score f t = 0
  · simp only [on,decide_true,ite_true]
    exact ⟨trivial,ht,by omega⟩
  simp only [on,decide_false,Bool.false_eq_true,ite_false]
  obtain ⟨_,ok,c⟩ := add_spec ht hu
  exact ⟨trivial,ok,by omega⟩

end GMP.Panels.Decoder

