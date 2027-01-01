import FastLDMI.Audit.GaleRows.Build
import FastLDMI.Scan.Code.Scalar
import FastLDMI.Pulse.Matrix

/-! Read the mask before obtaining the address of a data cell. -/

namespace FastLDMI.Audit.GaleRows
open LDMI MM Steps
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]

variable (x : Page V K)

/-- Read only two flags and their disjunction before branching. In
the false branch neither a data-row pointer nor a field value is read. -/
def lookup (i j : V) : Evaluation K :=
  let a := x.marked i
  let b := x.marked j
  if a || b then
    ⟨x.rows i j,[.fetch,.fetch,.arithmetic,.branch,.fetch,.fetch]⟩
  else
    ⟨0,[.fetch,.fetch,.arithmetic,.branch,.literal,.store]⟩

def view : Matrix V V K := Matrix.of fun i j => (lookup x i j).value

omit [DecidableEq V] in
theorem six (i j : V) : (lookup x i j).events.length = 6 := by
  dsimp only [lookup]
  split <;> rfl

def read (i j : V) : Pulse K :=
  let a := lookup x i j
  Pulse.invoke ⟨a.value,a.events.length⟩

omit [DecidableEq V] in
theorem read_eq (i j : V) : read x i j = Pulse.cell (view x) i j := by
  simp only [read,six]
  rfl

variable (d : Axis V) (r : List V) (s : Finset V) (B : Matrix V V K)

theorem miss {i j : V} (a : i ∉ r) (b : j ∉ r) :
    lookup (build d r s B x).value i j =
      ⟨0,[.fetch,.fetch,.arithmetic,.branch,.literal,.store]⟩ := by
  simp [lookup,build_marked,a,b]

theorem build_view :
    view (build d r s B x).value = Matrix.of (Gale.trim d r s B).val := by
  ext i j
  simp only [view,Matrix.of_apply,lookup,build_marked,build_entries,trim_at]
  by_cases a : i ∈ r <;> by_cases b : j ∈ r <;> simp [a,b]

theorem read_built (i j : V) :
    read (build d r s B x).value i j = Pulse.cell (Matrix.of (Gale.trim d r s B).val) i j := by
  rw [read_eq,build_view]

variable [DecidableEq K] {A : Type} {p q t : ℕ} {i j : A → V} {f : A → Scan.Data V K}

theorem scan_entry (c : Scan.Machine.Code d K p f)
    (a : Scan.Machine.Code d K q i) (b : Scan.Machine.Code d K t j)
    (u : A) (h : view x = (f u).B) :
    let z := read x (i u) (j u)
    z.val = (f u).B (i u) (j u) ∧
      (c.entry a b).time u = c.time u + a.time u + b.time u + z.time + 3 := by
  dsimp only
  rw [read_eq,h,Pulse.cell_time,Pulse.cell_val]
  refine ⟨rfl,?_⟩
  simp only [Scan.Machine.Code.entry,Scan.Machine.Code.use,Scan.Machine.Code.atIdx,
    Scan.Machine.Code.binary,Scan.Machine.Code.time,Scan.Machine.Atom.time]
  omega

end
end FastLDMI.Audit.GaleRows
