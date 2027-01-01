import FastLDMI.Audit.TrimRows.Step

/-! Run both membership tests, combine their answers, then choose between the addressed scalar in the saved row and a literal zero. The scalar procedure has no access to the whole matrix. -/

namespace FastLDMI.Audit.TrimRows
open LDMI Blocking MM
open scoped Matrix
noncomputable section

variable {T I K A : Type}

variable [DecidableEq T] (live : Finset T)

def active : Axes T I → Run T I Bool
  | .inl i => ⟨decide (i ∈ live),[.route (.inl i),.access (.mask i)]⟩
  | .inr i => ⟨true,[.route (.inr i),.one]⟩

def bits : Axes T I → List (Access T I)
  | .inl i => [.mask i]
  | .inr _ => []

theorem active_eq (i : Axes T I) :
    (active live i).result = Cells.active live i := by cases i <;> rfl

theorem active_value (i : Axes T I) :
    (active live i).value = Fixed.active live i := by cases i <;> rfl

theorem active_reads (i : Axes T I) :
    (active live i).addresses = bits i := by cases i <;> rfl

theorem active_cost (i : Axes T I) :
    (active live i).trace.length = 2 := by cases i <;> rfl

variable [Field K]

def cell (i : Axes T I) (line : Axes T I → K) (j : Axes T I) : Run T I K :=
  let x := active live i
  let y := active live j
  let z := x.value && y.value
  let p := x.trace ++ y.trace ++ [.both x.value y.value,.branch z]
  if z then ⟨line j,p ++ [.access (.fetch i j)]⟩
  else ⟨0,p ++ [.zero]⟩

theorem cell_cost (i : Axes T I) (line : Axes T I → K) (j : Axes T I) :
    (cell live i line j).trace.length = 7 := by
  simp only [cell]
  split <;> simp only [List.length_append,List.length_cons,List.length_nil,active_cost]

def input (i j : Axes T I) :=
  bits i ++ bits j ++ (if Fixed.active live i && Fixed.active live j then [.fetch i j] else [])

theorem reads (i : Axes T I) (line : Axes T I → K) (j : Axes T I) :
    (cell live i line j).addresses = input live i j := by
  have x := active_reads live i
  have y := active_reads live j
  unfold Run.addresses at x y
  simp only [Run.addresses,cell,active_value,input]
  split <;> simp only [List.filterMap_append,List.filterMap_cons,Step.atCell,
    List.filterMap_nil,x,y,List.append_nil]

theorem cell_eq (M : LDMI.Mat (Axes T I) K) (i j : Axes T I) :
    (cell live i (M i) j).result = Cells.trim M live i j := by
  have v : (cell live i (M i) j).value = (Cells.trim M live i j).value := by
    have x := congrArg Result.value (active_eq live i)
    have y := congrArg Result.value (active_eq live j)
    simp only [Run.result] at x y
    simp only [cell,Cells.trim,Cells.choose,Cells.conj,x,y]
    split <;> rfl
  exact Result.mk.injEq _ _ _ _ |>.mpr ⟨v,(cell_cost live i (M i) j).trans
    (Cells.trim_cost M live i j).symm⟩

end
end FastLDMI.Audit.TrimRows
