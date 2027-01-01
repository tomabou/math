import FastLDMI.Audit.BlockFrame.Cell
import FastLDMI.Tier.Maximum.Selected

/-! Four fixed cell procedures for the actual two clients. The terminal program takes stored subtype indices. No arbitrary embedding or predicate is an argument. -/

namespace FastLDMI.Audit.BlockFrame
open LDMI DTree Arbor Tier
open scoped Matrix
noncomputable section

variable {T I U V W K A : Type}

inductive Kernel (T I : Type) : Type → Type → Type where
  | corner (x : Root.Ends T) : Kernel T I Bool Bool
  | rows (x : Root.Ends T) : Kernel T I Bool (Axes T I)
  | square (s : Finset T) : Kernel T I s s
  | side (s : Finset T) : Kernel T I s (Axes T I)

def request : {U W : Type} → Kernel T I U W → U → W → Request T I
  | _,_,.corner none,i,j => .digits i j
  | _,_,.corner (some (a,b)),i,j => .dense (.choice a b i) (.choice a b j)
  | _,_,.rows none,_,_ => .digits false false
  | _,_,.rows (some (a,b)),i,j => .dense (.choice a b i) (.direct j)
  | _,_,.square s,i,j => .dense (.terminal s i) (.terminal s j)
  | _,_,.side s,i,j => .dense (.terminal s i) (.direct j)

def squareBlock : {U W : Type} → Kernel T I U W → Bool
  | _,_,.corner .. | _,_,.square .. => true
  | _,_,.rows .. | _,_,.side .. => false

variable [Field K] (B : Matrix (Axes T I) (Axes T I) K)

theorem corner_cell (x : Root.Ends T) (i j : Bool) :
    (cell B (request (.corner x) i j)).result = ⟨Root.edge x B i j,Root.cellFee⟩ := by
  rcases x with _|⟨a,b⟩
  · rw [request,digit_result]
    cases i <;> cases j <;> simp [Root.edge,bar]
  · exact dense_result B (.choice a b i) (.choice a b j)

theorem rows_cell (x : Root.Ends T) (i : Bool) (j : Axes T I) :
    (cell B (request (.rows x) i j)).result = ⟨Root.rows x B i j,Root.cellFee⟩ := by
  rcases x with _|⟨a,b⟩
  · rw [request,digit_result]
    simp [Root.rows]
  · exact dense_result B (.choice a b i) (.direct j)

theorem square_cell (s : Finset T) (i j : s) :
    let e := Maximum.atTerminal I s
    (cell B (request (.square s) i j)).result =
      ⟨(-(B.submatrix e e)) i j,Root.cellFee⟩ :=
  dense_result B (.terminal s i) (.terminal s j)

theorem side_cell (s : Finset T) (i : s) (j : Axes T I) :
    let e := Maximum.atTerminal I s
    (cell B (request (.side s) i j)).result =
      ⟨(-(B.submatrix e id)) i j,Root.cellFee⟩ :=
  dense_result B (.terminal s i) (.direct j)

end
end FastLDMI.Audit.BlockFrame
