import GMP.Panels.Decoder.Sort
import GMP.Panels.Decoder.Edges

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


abbrev Geometry := (ℕ × ℕ) × Array Bool × Edges

def compress (q : Geometry) : Run (Array Bool × Edges × Edges) :=
  Cost.bind (Cost.mul 2 q.1.2) fun n =>
  Cost.bind (frame sortEvents ((q.1.2,q.2.1),(n,q.1.1),q.2.2)) fun z =>
  graphPair (z.1.1,z.1.2,z.2.2)

theorem compress_checked : Checked Bit compress := by
  certify_cost [sortEvents_checked,graphPair_checked]

def solve (q : Geometry × Registers) : Run Registers :=
  Cost.bind (frame compress ((q.1.1.2,q.2),q.1)) fun z =>
  cofactor ((z.1.1,z.2.1,z.1.2),z.2.2)

theorem solve_checked : Checked Bit Decoder.solve := by
  certify_cost [compress_checked,cofactor_checked]

variable {S : Stroke p} {bits : ℕ}

theorem compress_spec (tree : Encodes b₀ S.tree) (r : RanksOf S I)
    (fit : ∀ e, S.rank e < 2^bits) :
    let z := compress ((bits,p),b₀,I)
    z.1.1 = b₀ ∧ (∃ B : S.Pins, EdgesOf B.forest z.1.2.1 ∧ EdgesOf B.extra z.1.2.2) ∧
      z.2 ≤ 22+p*86+bits*(42+100*p) := by
  obtain ⟨⟨U,ord⟩,tm⟩ := sortEvents_spec r fit
  obtain ⟨eq,out,c⟩ := graphPair_spec tree ord
  simp only [compress,Cost.bind,frame,Cost.mul]
  exact ⟨eq,out,by omega⟩

def cost (p bits : ℕ) := 9000*(p+1)*(Time.width (p+1)+bits+1)

theorem solve_spec (tree : Encodes b₀ S.tree) (r : RanksOf S I)
    (fit : ∀ e, S.rank e < 2^bits) (hf : Bits f L)
    (answer : ∀ B : S.Pins, B.fragment.Answer f u) :
    let z := Decoder.solve (((bits,p),b₀,I),L)
    (∃ B : S.Pins, ∃ v, Bits v z.1 ∧ B.fragment.Answer f v) ∧ z.2 ≤ cost p bits := by
  obtain ⟨eq,⟨B,hT,hD⟩,tm⟩ := compress_spec tree r fit
  obtain ⟨out,c⟩ := cofactor_spec (P:=B.fragment) tree hT hD hf (answer B)
  simp only [Decoder.solve,Cost.bind,frame,eq]
  refine ⟨⟨B,out⟩,?_⟩
  unfold cost
  simp only [Prod.mk.eta] at c
  unfold solverPrice at c
  ring_nf at tm c ⊢
  omega

end GMP.Panels.Decoder
