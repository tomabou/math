import FastLDMI.GuardRows.Gated
import FastLDMI.Window.Recode.Index

/-! The two reads of the reindexing array are paid before each data access. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

variable [DecidableEq U] [Field K]

def mapped (e : U → V) (r : V → Line V K) (i j : U) : Result K :=
  let t := read r (e i) (e j)
  ⟨t.val,t.time+2⟩

omit [DecidableEq U] in
theorem mapped_ok (e : U → V) (r : V → Line V K) (i j : U) :
    mapped e r i j = ⟨(view r).submatrix e e i j,9⟩ := by
  simp only [mapped,read_eq]
  rfl

def copy (e : U → V) (r : V → Line V K) (i : U) (init : U → K) :
    List U → Result (U → K)
  | [] => ⟨init,4⟩
  | j::l =>
    let a := copy e r i init l
    let t := mapped e r i j
    ⟨Function.update a.value j t.value,a.cost+(t.cost+23)⟩

theorem copy_eq (e : U → V) (r : V → Line V K) (i : U) (init : U → K) (l : List U) :
    copy e r i init l = Cells.copy ((view r).submatrix e e) i init l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [copy,Cells.copy,mapped_ok,ih]
    rfl

def copyRow (u : Axis U) (e : U → V) (r : V → Line V K) (i : U) :=
  Cells.tab u fun j =>
    let t := mapped e r i j
    ⟨t.value,t.cost+23⟩

omit [DecidableEq U] in
theorem copyRow_eq (u : Axis U) (e : U → V) (r : V → Line V K) :
    copyRow u e r = Cells.dense u ((view r).submatrix e e) := by
  funext i
  simp only [copyRow,mapped_ok]
  rfl

def rows (u : Axis U) (C : Finset U) (e : U → V) (r : V → Line V K) :
    Result (Matrix U U K) :=
  let z := Cells.zeroes u K
  let o := Cells.tab u (Cells.ifHere C (copyRow u e r) z.value)
  ⟨Matrix.of o.value,z.cost+o.cost+8⟩

theorem rows_eq (u : Axis U) (C : Finset U) (e : U → V) (r : V → Line V K) :
    rows u C e r = Cells.rows u C ((view r).submatrix e e) := by
  simp only [rows,copyRow_eq]
  rfl

variable [Fintype U]

def root (u : Axis U) (e : U → V) (g : V → U) (b : Arbor.Bed V K) (r : V → Line V K) :
    Result (Arbor.Bed U K) :=
  let m := Cells.vector u (g ∘ b.m ∘ e)
  let q := Cells.vector u (b.q ∘ e)
  let a := rows u univ e r
  ⟨⟨m.value,q.value,a.value⟩,m.cost+q.cost+a.cost+16⟩

theorem root_eq (u : Axis U) (e : U → V) (g : V → U) (b : Arbor.Bed V K)
    (r : V → Line V K) (h : view r = b.B) :
    root u e g b r = Cells.copyBed u (Recode.bed e g b) := by
  simp only [root,rows_eq,h]
  rfl

end
end FastLDMI.GuardRows
