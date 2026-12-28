import GMP.Execution.Stores

/-!
# No recursive appeal to a sparse operation

Accept the small fragment used to implement the sparse library. The
predicate inspects both arms of each branch. It rejects every sparse call,
every loop, and every instruction that allocates or exchanges a record.
The kernel checks all three syntax trees by reduction.
-/

namespace GMP.Execution.Direct

variable {F : Type}

def term {X Y : Type} : ScalarTerm F X Y → Bool
  | .value _ _ | .idx _ _ _ | .read _ _ _ _ | .size _ | .conj _ _ => true
  | .input _ t => term t
  | .branch b p q => term b && term p && term q
  | .bind p q => term p && term q
  | _ => false

def code {X Y : Type} : Code F X Y → Bool
  | .value _ | .store _ _ _ _ | .update _ _ _ _ => true
  | .observe t => term t
  | .input _ p | .frame p => code p
  | .branch b p q => term b && code p && code q
  | .bind t p => term t && code p
  | .pipe p q => code p && code q
  | _ => false

theorem routines (F : Type) :
    code (Table.header F) = true ∧ term (Table.readCells F) = true ∧
    code (Table.writeCells F) = true :=
  ⟨rfl,rfl,rfl⟩

end GMP.Execution.Direct
