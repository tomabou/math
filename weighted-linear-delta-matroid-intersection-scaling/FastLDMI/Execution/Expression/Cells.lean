import FastLDMI.Execution.Expression.Scatter

/-! All keys refer to initialized slots in one array. Reading a visible handle is equivalent to fetching the corresponding slot, without calling the cell program again. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

def entryCells (k : Key I) (p : I → Evaluation B) : Evaluation (I → Option B) :=
  letI := addressEq (entryCursor k)
  scatter p k id (fun _ => none)

theorem entryCells_view (k : Key I) (p : I → Evaluation B) :
    (entryCells k p).events = (entryTable k p).events ∧
      ∀ i, (entryCells k p).value i = some ((entryTable k p).value i) := by
  letI := addressEq (entryCursor k)
  refine ⟨scatter_events p k id _,fun i => ?_⟩
  have h : ∀ j, (p j).Emits (p j).value (p j).events.length := fun _ => ⟨rfl,rfl⟩
  rw [(entryTable_exact k h).1,entryCells,scatter_value,List.map_id,fills,
    if_pos ((entryCursor k).contains i)]

def entryLoad (c : I → Option B) (i : I) : Evaluation (Option B) :=
  ⟨c i,[.fetch]⟩

theorem entryLoad_table (K : Type) [Field K] (k : Key I)
    (p : I → Evaluation B) (i : I) :
    entryLoad (entryCells k p).value i =
      let z := entryOp (K:=K) .read ((entryTable k p).value,i)
      ⟨some z.value,z.events⟩ := by
  rw [entryLoad,(entryCells_view k p).2]
  rfl

theorem entryLoad_mask (K : Type) [Field K] (p : Fin m → Evaluation Bool) (i : Fin m) :
    (entryCells (.ix m) p).events = (numberMask p).events ∧
      entryLoad (entryCells (.ix m) p).value i =
        let z := entryOp (K:=K) .member ((numberMask p).value,i)
        ⟨some z.value,z.events⟩ := by
  refine ⟨(entryCells_view (.ix m) p).1.trans (numberMask_view p).2.symm,?_⟩
  rw [entryLoad_table K,entryTable,← (numberMask_view p).1]
  rfl

end FastLDMI.Steps
