import GMP.Panels.Decoder.Arithmetic

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


theorem add_spec (hu : Bits u L) (ht : Bits t M) :
    let z := fill addAt 0 (p,L,M)
    z.1.1 = (L,M) ∧ Bits (u+t) z.1.2 ∧ z.2 ≤ 3+p*13 := by
  apply indexed (k:=6)
  intro i
  simp [addAt,Cost.bind,Cost.read,fadd,ret,hu.2 i,ht.2 i]

theorem rise_spec (hT : EdgesOf T I) (ha : Bits a L) :
    let z := fill riseAt 0 (p,I,L)
    z.1.1 = (I,L) ∧ Bits (grad T a) z.1.2 ∧ z.2 ≤ 3+p*15 := by
  apply indexed (k:=8)
  intro i
  simp [riseAt,Cost.bind,Cost.read,fadd,ret,hT.2 i,ha.2 (T i).1,ha.2 (T i).2,grad]

theorem single_spec (x : Fin p) :
    let z := fill singleAt 0 (p,x.val)
    z.1.1 = x.val ∧ Bits (one x) z.1.2 ∧ z.2 ≤ 3+p*9 := by
  apply indexed (k:=2)
  intro i
  by_cases h : x=i
  · simp [singleAt,branch,Cost.eq,ret,one,h]
  simp [singleAt,branch,Cost.eq,ret,one,h,← Fin.ext_iff]

theorem flag_spec (R : Rep F s) (x : Fin p) :
    let z := fill flagAt 0 (p+1,x.succ.val,s.1.2)
    z.1.1 = (x.succ.val,s.1.2) ∧ Bits (P.flag F x) z.1.2 ∧ z.2 ≤ 3+(p+1)*11 := by
  apply indexed (k:=4)
  intro i
  by_cases h : x.succ=F.c i
  · simp [flagAt,Cost.bind,Cost.read,R.colors i,branch,Cost.eq,ret,Fragment.flag,one,h]
  have ne : x.val+1 ≠ (F.c i).val := fun eq => h (Fin.ext eq)
  simp [flagAt,Cost.bind,Cost.read,R.colors i,branch,Cost.eq,ret,Fragment.flag,one,h,ne]

theorem chord_spec (tree : Encodes b₀ P.tree) (hu : Bits u L) :
    let z := fill chordAt 0 (p,b₀,L)
    z.1.1 = (b₀,L) ∧ Bits (P.chord u) z.1.2 ∧ z.2 ≤ 3+p*11 := by
  apply indexed (k:=4)
  intro i
  cases h : P.tree i <;>
    simp [chordAt,branch,Cost.bind,Cost.read,ret,tree.2 i,hu.2 i,Fragment.chord,h]

end GMP.Panels.Decoder
