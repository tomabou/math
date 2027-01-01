import FastLDMI.PressAudit.Cost

/-! A remapped column admits three scalar reads and a direct column admits one row-pointer store. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

/-- Strided column handle. The matrix reference stays in the enclosing
loop frame. Each iteration keeps its own column index. -/
structure Column (U W K : Type) where
  matrix : Matrix U W K
  atCol : W

namespace Column
def view (x : Column U W K) (i : U) := x.matrix i x.atCol

def fix (X : Matrix U W K) (j : W) : Evaluation (Column U W K) :=
  ⟨⟨X,j⟩,[.load,.load,.store]⟩

theorem fix_ok (X : Matrix U W K) (j : W) :
    denotes view (events (fix X j)) = charge (Pulse.read Xᵀ j) := rfl

/-- Given a prebound column handle, copy its fixed index, read the row,
then read one scalar from that row. -/
def read (x : Column U W K) (i : U) : Evaluation K :=
  let j := x.atCol
  let r := x.matrix i
  ⟨r j,[.load,.fetch,.fetch]⟩

theorem read_ok (x : Column U W K) (i : U) :
    events (read x i) = charge (Pulse.read x.view i) := rfl

/-- Both array handles and the column number are in the enclosing
frame. Three data-dependent reads implement the composition. -/
def gather (p : V → U) (x : Column U W K) (i : V) : Evaluation K :=
  let u := p i
  let r := x.matrix u
  ⟨r x.atCol,[.fetch,.fetch,.fetch]⟩

theorem gather_ok (p : V → U) (x : Column U W K) (i : V) :
    events (gather p x i) = charge (Pulse.read (x.view ∘ p) i) := rfl

theorem gather_time (p : V → U) (x : Column U W K) (i : V) :
    (gather p x i).events.length = 3 := rfl

variable [DecidableEq U] [DecidableEq W]

/-- The functional update records the poststate of one in-place
scalar store, through a previously fetched row pointer. -/
def put (x : Column U W K) (i : U) (v : K) : Evaluation (Column U W K) :=
  let r := x.matrix i
  let y := Function.update r x.atCol v
  let Y := Matrix.of (Function.update (β := fun _ => W → K) x.matrix i y)
  ⟨⟨Y,x.atCol⟩,[.load,.fetch,.load,.store]⟩

theorem put_ok (x : Column U W K) (i : U) (v : K) :
    denotes view (events (put x i v)) = charge (Pulse.put x.view i v) := by
  apply (denotes_iff ..).mpr
  refine ⟨funext fun j => ?_,rfl⟩
  by_cases e : j = i
  · subst j
    simp [view,events,put,Pulse.put]
  simp [view,events,put,Pulse.put,Function.update_of_ne e]

theorem disjoint (x : Column U W K) (i : U) (v : K) (j : W) (e : j ≠ x.atCol) (u : U) :
    (put x i v).value.matrix u j = x.matrix u j := by
  by_cases h : u = i
  · subst u
    simp [put,Function.update_of_ne e]
  simp [put,Function.update_of_ne h]

end Column

end
end FastLDMI.PressAudit
