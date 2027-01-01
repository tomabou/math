import LDMI.Execution

/-! Scalar addressing for the reference evaluator. The evaluator materialises
the cells of a tabulation. A later read reuses the saved value.
Only the loop execution rules determine costs. -/
namespace LDMI
variable {I B : Type}

namespace Axis

def size {I : Type} (d : Axis I) : ℕ :=
  match d with
  | .fin n _ => n
  | .sum a b => a.size + b.size

def address {I : Type} (d : Axis I) : I → ℕ :=
  match d with
  | .fin _ _ => Fin.val
  | .sum a b => Sum.elim a.address fun j => a.size + b.address j

theorem length_size (d : Axis I) : d.indices.length = d.size := by
  induction d with
  | fin => simp [size,indices]
  | sum a b l r => simp only [size,indices,List.length_append,List.length_map,l,r]

theorem address_lt (d : Axis I) (i : I) : d.address i < d.indices.length := by
  rw [length_size]
  induction d with
  | fin => exact i.isLt
  | sum a b l r =>
    cases i with
    | inl x => exact (l x).trans_le (Nat.le_add_right _ _)
    | inr y => exact Nat.add_lt_add_left (r y) _

theorem at_address (d : Axis I) (i : I) : d.indices[d.address i]'(d.address_lt i) = i := by
  induction d with
  | fin n _ =>
    simp only [indices,address,List.getElem_finRange]
    rfl
  | sum a b l r =>
    cases i with
    | inl x =>
      simp only [indices,address,Sum.elim_inl]
      rw [List.getElem_append_left (by simpa only [List.length_map] using a.address_lt x),
          List.getElem_map,l]
    | inr y =>
      simp only [indices,address,Sum.elim_inr]
      rw [List.getElem_append_right (by simp only [List.length_map,a.length_size]; omega)]
      simp only [List.length_map,a.length_size,Nat.add_sub_cancel_left,List.getElem_map,r]

end Axis

/-- Both interpreters share the same tabulation. Each slot reads from the
array of results of a *single* enumeration. The cost observation uses the
same cells and has no influence on the returned values. -/
def materialize {C D : Type} {d : Axis I} (k : LoopBound d) (body : I → C) (val : C → B)
    (done : (I → B) → List C → D) : D :=
  let cells := k.indices.map body
  let a := (cells.map val).toArray
  let read := fun i => a[d.address i]'(by
    simpa only [a,cells,k.full,List.size_toArray,List.length_map] using d.address_lt i)
  done read cells

theorem materialize_eq {C D : Type} {d : Axis I} (k : LoopBound d) (body : I → C) (val : C → B)
    (done : (I → B) → List C → D) :
    materialize k body val done = done (fun i => val (body i)) (d.indices.map body) := by
  unfold materialize
  simp only [k.full]
  congr 1
  funext i
  simp only [List.getElem_toArray,List.getElem_map,d.at_address]

end LDMI
