import GMP.Constants.Syntax
import GMP.Execution.Append

/-!
# Checking domains without adding large literals

The domain checks, the append loop used to initialize a dense
array and their structural routing need no new positive literal.
-/

namespace GMP.Execution.Constants

variable {F X Y : Type}

private theorem borrowed (v : Transfer F X Y) : view v.view = transfer v := by
  induction v with
  | split _ _ p q | comp _ _ p q => simp [view,Transfer.view,transfer,p,q]
  | _ => rfl

private theorem guarded_term (a : ScalarTerm F X Y) (h : term a = []) :
    term a.protect = [] := by
  induction a with
  | idx f p q =>
    rw [term,List.append_eq_nil_iff] at h
    cases f <;> simp [ScalarTerm.protect,ScalarTerm.guardIndex,term,h.1,h.2,view,fields]
  | field f p q =>
    rw [term,List.append_eq_nil_iff] at h
    cases f <;> simp [ScalarTerm.protect,ScalarTerm.guardField,term,h.1,h.2]
  | read d v i y =>
    simp only [term,List.append_eq_nil_iff] at h
    simp [ScalarTerm.protect,ScalarTerm.guardRead,term,view,h.1.1,h.1.2,h.2]
  | branch _ _ _ t l r =>
    simp only [term,List.append_eq_nil_iff] at h
    simp [ScalarTerm.protect,term,t h.1.1,l h.1.2,r h.2]
  | bind _ _ l r =>
    rw [term,List.append_eq_nil_iff] at h
    simp [ScalarTerm.protect,term,l h.1,r h.2]
  | input _ _ ih =>
    rw [term,List.append_eq_nil_iff] at h
    simp [ScalarTerm.protect,term,h.1,ih h.2]
  | _ => exact h

theorem guarded_body (a : Code F X Y) (h : literals a = []) :
    literals a.explicit = [] := by
  induction a with
  | observe t => exact guarded_term t h
  | input _ _ ih | loop _ _ ih | untilFlag _ _ ih =>
    rw [literals,List.append_eq_nil_iff] at h
    simp [Code.explicit,literals,h.1,ih h.2]
  | output _ _ ih =>
    rw [literals,List.append_eq_nil_iff] at h
    simp [Code.explicit,literals,ih h.1,h.2]
  | frame _ ih => exact ih h
  | branch a _ _ l r =>
    simp only [literals,List.append_eq_nil_iff] at h
    simp [Code.explicit,literals,guarded_term a h.1.1,l h.1.2,r h.2]
  | bind t _ ih =>
    rw [literals,List.append_eq_nil_iff] at h
    simp [Code.explicit,literals,guarded_term t h.1,ih h.2]
  | invoke _ _ _ _ l r =>
    simp only [literals,List.append_eq_nil_iff] at h
    simp [Code.explicit,literals,h.1.1,l h.1.2,r h.2]
  | pipe _ _ l r =>
    rw [literals,List.append_eq_nil_iff] at h
    simp [Code.explicit,literals,l h.1,r h.2]
  | alloc | extend =>
    rw [literals,List.append_eq_nil_iff] at h
    simp [Code.explicit,Code.buildRows,Code.pushRow,literals,view,fields,
      transfer,h.1,h.2]
  | store =>
    simp only [literals,List.append_eq_nil_iff] at h
    simp [Code.explicit,Code.guardStore,literals,term,view,borrowed,transfer,h.1.1,h.1.2,h.2]
  | update =>
    simp only [literals,List.append_eq_nil_iff] at h
    simp [Code.explicit,Code.guardUpdate,literals,term,view,borrowed,transfer,h.1.1,h.1.2,h.2]
  | _ => exact h

end GMP.Execution.Constants
