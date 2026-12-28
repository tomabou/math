import GMP.Panels.Decoder.AuxVector
import GMP.Panels.Decoder.Locations

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


variable {J : Edges}

theorem answer_spec (tree : Encodes b₀ P.tree) (hT : EdgesOf P.T I) (hD : EdgesOf P.D J)
    (hf : Bits f L) (R : Rep F s) (a : P.Answer f u) {q : ℕ × ℕ}
    (k : Located F p q) :
    let z := Decoder.answer (((p,b₀,I,L,s),J),q)
    (∃ v, Bits v z.1 ∧ P.Answer f v) ∧ z.2 ≤ 65+p*134 + 3*price (p+1) p := by
  cases k with
  | none no =>
    obtain ⟨_,⟨v,out,ok⟩,tm⟩ := baseVector_spec (J:=J) tree hT hf R
    simp only [Decoder.answer,branch,Cost.lt,lt_self_iff_false,decide_false,
      Bool.false_eq_true,ite_false]
    exact ⟨⟨v,out,P.no_choice R (fun j => no j j.isLt) a (ok u)⟩,by omega⟩
  | only x on _ uniq =>
    obtain ⟨left,⟨w,hi,gen⟩,tt⟩ := generator_spec (L:=L) tree hT hD R on
    obtain ⟨right,⟨v,lo,ok⟩,tm⟩ := baseVector_spec (J:=J) tree hT hf R
    obtain ⟨_,out,c⟩ := pick_spec hf hi lo
    simp only [Decoder.answer,branch,Cost.lt,x.isLt,decide_true,ite_true,Cost.bind,frame,
      left,useSecond,lt_self_iff_false,decide_false,Bool.false_eq_true,ite_false,right]
    exact ⟨⟨_,out,P.one_choice R gen (fun j => uniq j j.isLt) a (ok u)⟩,by omega⟩
  | many x y l r ne =>
    obtain ⟨left,⟨w,hi,gx⟩,tt⟩ := generator_spec (L:=L) tree hT hD R l
    obtain ⟨right,⟨v,lo,gy⟩,tm⟩ := generator_spec (L:=L) tree hT hD R r
    obtain ⟨_,out,c⟩ := pick_spec hf hi lo
    simp only [Decoder.answer,branch,Cost.lt,x.isLt,y.isLt,decide_true,ite_true,Cost.bind,frame,
      left,useSecond,right]
    exact ⟨⟨_,out,P.several f gx gy ne⟩,by omega⟩

end GMP.Panels.Decoder

