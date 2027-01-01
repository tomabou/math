import FastLDMI.MM.Compact

/-!
The mask compaction loop uses a single decreasing counter. The scalar
just below it is both the new counter and the index to inspect. No
enumeration list has to be formed. The loop's accumulator contains the
chosen indices in increasing order, with a length word.
-/
namespace FastLDMI.Audit.FieldCheck.Counter
open MM MM.Schur

variable {m k : ℕ}

def gatherDown (b : Flags m) : (k : ℕ) → k ≤ m → Bucket m → Result (Bucket m)
  | 0,_,u => ⟨u,1+1⟩
  | i+1,e,u =>
    let j : Fin m := ⟨i,e⟩
    let read := (Code.read (F := ℕ)).run (b,j)
    let v : Bucket m := ⟨j :: u.items,⟨u.count.length+1,by rw [u.count.correct,List.length_cons]⟩⟩
    let y := gatherDown b i (Nat.le_of_succ_le e) (if read.value then v else u)
    ⟨y.value,1+1+1+read.cost+2+2+1+2+1+1+1+y.cost⟩

def order (e : k ≤ m) : List (Fin m) := (List.finRange k).map (Fin.castLE e)

theorem order_succ (e : k+1 ≤ m) :
    order e = order (Nat.le_of_succ_le e) ++ [⟨k,e⟩] := by
  rw [order,List.finRange_succ_last,List.map_append,List.map_map]
  rfl

theorem order_all (m : ℕ) : order (le_refl m) = List.finRange m := by
  change (List.finRange m).map id = _
  rw [List.map_id]

theorem gather_spec (b : Flags m) (e : k ≤ m) (u : Bucket m) :
    (gatherDown b k e u).value.items = (order e).filter b ++ u.items ∧
    (gatherDown b k e u).cost = 2 + 14*k := by
  induction k generalizing u with
  | zero => simp [gatherDown,order]
  | succ i ih =>
    rw [gatherDown]
    simp only [order_succ,List.filter_append,Code.run_eq,Code.work,ih]
    cases h : b (⟨i,e⟩ : Fin m) <;> simp [Nat.mul_succ,h] <;> omega

end FastLDMI.Audit.FieldCheck.Counter
