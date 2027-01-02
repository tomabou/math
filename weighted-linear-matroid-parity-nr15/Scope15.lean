import NR53.OperationAudit
import NR53.InitLabReadSeal

/-!
# Direct implementation of a scoped table read

The entry evaluator and the output copier use only ordinary instructions.
The body may contain further scopes. Its input table below is indexed by
the triple (t,i,j), and each entry is supplied by the metered evaluator.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.ScopeAudit
open NR53

variable {F X Y : Type}

/-- Structural exclusion of the scope instruction in all subprograms,
including untaken branches and the five parts of a recursive call. -/
def NoScope : {A B : Type} → Code F A B → Prop
  | _, _, .scope _ _ _ => False
  | _, _, .seq a b => NoScope a ∧ NoScope b
  | _, _, .pair a b => NoScope a ∧ NoScope b
  | _, _, .branch t a b => NoScope t ∧ NoScope a ∧ NoScope b
  | _, _, .loop p => NoScope p
  | _, _, .halveLoop p => NoScope p
  | _, _, .divide leaf start child join finish =>
      NoScope leaf ∧ NoScope start ∧ NoScope child ∧ NoScope join ∧ NoScope finish
  | _, _, _ => True

theorem literal_noScope (a : Scope.Cell F Y) :
    NoScope (ReadAudit.literal X a) := by
  induction a <;> simp [ReadAudit.literal, NoScope, *]

theorem project_noScope (boundary : Scope.Seal F Y) :
    NoScope (ReadAudit.project boundary) := by
  induction boundary <;>
    simp [ReadAudit.project, ReadAudit.step, NoScope, literal_noScope, *]

theorem copy_noScope (F X R : Type) :
    NoScope (ReadAudit.copy F X R) := by
  simp [ReadAudit.copy, ReadAudit.step, NoScope]

variable [Field F]

theorem reader_noScope (reader : Chip F X Y) :
    NoScope reader.code := by
  induction reader <;> simp [Chip.code, Chip.sigma, Chip.term, NoScope, *]

variable [DecidableEq F]

/-- One actual lookup plus the full evaluation of its entry fits one
read slot. Computing the body against this table and then running the
copier gives exactly the value and time charged to the scoped block. -/
theorem metered_scope (reader : Scope.ReaderChip F X) (boundary : Scope.Seal F Y)
    (body : Code F (X × Scope.Sheets F) Y) (q w n : ℕ) (x : X) :
    let k := (1+q) * (1+reader.charge w)
    let entry := fun t i j : ℕ => reader.code.metered (1+q) ((x,t,i,j),w)
    let table : Scope.Sheets F := fun t i j => (entry t i j).1
    let work := body.metered k (x,table)
    let copied := (ReadAudit.project boundary).metered k (work.1,n)
    let result := (Code.scope reader boundary body).metered (1+q) ((x,w),n)
    NoScope reader.code ∧ NoScope (ReadAudit.project boundary) ∧
      (∀ t i j, (entry t i j).1 = reader.eval w (x,t,i,j) ∧
        (1+q) + (entry t i j).2 ≤ k) ∧
      copied = (boundary.copy n work.1, boundary.bill k n) ∧
      result.1 = copied.1 ∧ result.2 = work.2 + copied.2 := by
  intro k entry table work copied result
  have cell : ∀ t i j, (entry t i j).1 = reader.eval w (x,t,i,j) ∧
      (1+q) + (entry t i j).2 ≤ k :=
    fun t i j => reader.metered_entry (x,t,i,j) w q
  have eq : table = Scope.sheets reader w x := by
    funext t i j
    exact (cell t i j).1
  have pass : copied = (boundary.copy n work.1, boundary.bill k n) :=
    ReadAudit.project_exact boundary n work.1
  have exactRun : result = (boundary.copy n work.1, work.2 + boundary.bill k n) := by
    dsimp only [work]
    rw [eq]
    rfl
  refine ⟨reader_noScope reader, project_noScope boundary, cell, pass, ?_⟩
  rw [exactRun, pass]
  exact ⟨rfl, rfl⟩

#print axioms reader_noScope
#print axioms project_noScope
#print axioms copy_noScope
#print axioms metered_scope

end NR15.ScopeAudit
