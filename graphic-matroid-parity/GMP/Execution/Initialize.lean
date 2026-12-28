import GMP.Execution.Protect

/-!
# Building a dense array by scalar appends

A second implementation of every fill starts with a fresh array name
and a zero length. The fixed initialization loop reads and updates
that length on every iteration. This version charges the bookkeeping
even at length zero and needs no bulk allocation instruction.
-/

namespace GMP.Execution

open Domain ScalarTrace

variable {F X Y : Type} {b : Bool}

/-- The same fields may be moved as a record. -/
def ScalarTrace.Format.moving {b : Bool} {Y : Type} :
    Format F b Y → Format F true Y
  | .unit => .unit
  | .index => .index
  | .bit => .bit
  | .field => .field
  | .pair l r => .pair l.moving r.moving
  | .sparse => .sparse
  | .table c => .table c

theorem ScalarTrace.Format.moving_width (d : Format F b Y) :
    d.moving.width = d.width := by
  induction d with
  | pair _ _ l r => exact congrArg₂ Nat.add l r
  | _ => rfl

namespace Code

/-- Carry the owner and a read-only copy of the scalar row into append. -/
def pushRow (d : Format F false Y) (v : ReadView F X Y) :
    Code F (ℕ × X × Array Y) (X × Array Y) :=
  .input (.comp .snd (.comp (.save d (.comp (.fst .arg) v)) .assoc))
    (.frame (.append d.moving))

def buildRows (d : Format F false Y) (n : ReadView F X ℕ) (v : ReadView F X Y) :
    Code F X (X × Array Y) :=
  .invoke .unit (.lit .unit ()) (.fresh d.moving)
    (.loop (.comp (.fst .arg) n) (pushRow d v))

variable [Field F] [DecidableEq F]

private theorem row_loop (d : Format F false Y) (v : ReadView F X Y)
    (r i : ℕ) (x : X) (a : Array Y) :
    let p := pushRow d v
    let z := repeatFrom p.eval r i (x,a)
    rounds p.eval p.Defined r i (x,a) ∧
      z.1 = (x,a ++ Array.replicate r (v.run x)) ∧
      z.2.length = 1+r*(d.width+5) := by
  induction r generalizing i a with
  | zero => simp [rounds,repeatFrom]
  | succ r ih =>
    obtain ⟨ok,out,charge⟩ := ih (i+1) (a.push (v.run x))
    have first : (pushRow d v).eval (i,x,a) =
        ((x,a.push (v.run x)),.load :: (List.replicate d.width .store ++
          [.arithmetic,.store])) := by
      simp only [pushRow,eval,Transfer.run,ReadView.run,carry,ScalarTrace.extend,
        Format.access_eq,Format.moving_width]
    simp only [rounds,repeatFrom,first,ok,out,charge,List.length_cons,List.length_append,
      List.length_nil,List.length_replicate,Nat.succ_mul]
    refine ⟨⟨trivial,trivial⟩,?_,by omega⟩
    rw [Array.replicate_succ',Array.push_eq_append,Array.append_assoc]

/-- Includes issuing a name, updating the counter, storing the length,
binding the new owner and testing the final loop guard. -/
theorem buildRows_exact (d : Format F false Y) (n : ReadView F X ℕ)
    (v : ReadView F X Y) (x : X) :
    let p := buildRows d n v
    p.Defined x ∧ (p.eval x).1 = (x,Array.replicate (n.run x) (v.run x)) ∧
      (p.eval x).2.length = 5+n.run x*(d.width+5) := by
  obtain ⟨ok,out,charge⟩ := row_loop d v (n.run x) 0 x #[]
  simp only [buildRows,Defined,eval,ReadView.run,Execution.fresh,join,ok,out,charge,
    Array.empty_append,List.length_append,List.length_nil,List.length_cons]
  exact ⟨⟨trivial,trivial⟩,trivial,by omega⟩

omit [Field F] [DecidableEq F] in
theorem fill_exact (d : Format F false Y) (r : ℕ) (y : Y) :
    (fillCells d y r).1 = Array.replicate r y ∧
      (fillCells d y r).2.length = 1+r*(d.width+2) := by
  induction r with
  | zero => simp [fillCells]
  | succ r ih =>
    simp only [fillCells,Format.access_eq,ih.1,ih.2,Array.replicate_succ,
      List.length_cons,List.length_append,List.length_replicate,Nat.succ_mul]
    exact ⟨trivial,by omega⟩

theorem buildRows_spec (d : Format F false Y) (n : ReadView F X ℕ)
    (v : ReadView F X Y) (x : X) :
    (buildRows d n v).Defined x ∧
      Within ((Code.extend d n v).eval x) ((buildRows d n v).eval x) := by
  obtain ⟨ok,out,charge⟩ := buildRows_exact d n v x
  obtain ⟨val,cost⟩ := fill_exact d (n.run x) (v.run x)
  refine ⟨ok,?_,?_⟩
  · simp only [eval,post,out,val]
  simp only [eval,post,charge,cost,Nat.mul_add,Nat.mul_one]
  omega

end Code
end GMP.Execution
