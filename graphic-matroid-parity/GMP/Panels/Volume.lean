import GMP.Panels.Executed

/-!
# Work proportional to the selected sibling lists
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack Ancestry Finset

variable {S : Type} {n h i len cap : ℕ}
  {b : Book} {p z : Positions (Fin n)} {F : Funds S}

def extent (b : Book) (x : Fin n) := b.sizeOfList x.val

def sizePair (b : Book) (p : Positions (Fin n)) (i : ℕ) :=
  extent b (p i).1 + extent b (p i).2

def width (b : Book) (xs : List (Fin n)) := (xs.map (extent b)).sum

def segment (b : Book) (p : Positions (Fin n)) (len i : ℕ) :=
  ∑ k ∈ range len, sizePair b p (i+k)

theorem segment_zero (b : Book) (p : Positions (Fin n)) (i : ℕ) :
    segment b p 0 i = 0 := by simp [segment]

theorem segment_step (b : Book) (p : Positions (Fin n)) (len i : ℕ) :
    segment b p (len+1) i = sizePair b p i + segment b p len (i+1) := by
  simp only [segment,sum_range_succ',Nat.add_zero]
  rw [Nat.add_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [show i+(k+1) = i+1+k by omega]

theorem even_slot (z : Positions (Fin n)) (d : ℕ) : slots z (2*d) = (z d).1 := by
  simp [slots]

theorem odd_slot (z : Positions (Fin n)) (d : ℕ) : slots z (2*d+1) = (z d).2 := by
  simp only [slots,show (2*d+1)%2 ≠ 0 by omega,ite_false,show (2*d+1)/2 = d by omega]

theorem sequence_step (z : Positions (Fin n)) (len : ℕ) :
    sequenceOf z (len+1) = sequenceOf z len ++ [(z (len+1)).1,(z (len+1)).2] := by
  change (List.range (2*(len+1+1))).map (slots z) = _
  rw [Nat.mul_succ, List.range_succ,List.range_succ]
  simp only [sequenceOf,List.map_append,List.map_cons,List.map_nil,even_slot,odd_slot,
    List.append_assoc,List.cons_append,List.nil_append]

theorem width_segment (b : Book) (p : Positions (Fin n)) (h : ℕ) :
    width b (sequenceOf p h) = segment b p (h+1) 0 := by
  induction h with
  | zero =>
    have e : sequenceOf p 0 = [(p 0).1,(p 0).2] := rfl
    rw [e]
    simp [width,segment,sizePair]
  | succ h ih =>
    rw [sequence_step]
    simp only [width,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero] at ih ⊢
    rw [ih,segment,segment]
    conv_rhs => rw [sum_range_succ]
    simp only [sizePair,zero_add]

theorem cost_segment (F : Funds S) (b : Book) (p : Positions (Fin n)) (len i : ℕ) :
    cost F b p len i =
      (4*F.price+33)*segment b p len (i+1) + 69*len + 1 + 2*F.price*(i+len)*len := by
  induction len generalizing i with
  | zero => simp [cost,segment_zero]
  | succ len ih =>
    rw [cost,ih,segment_step]
    simp only [pairCost,expense,sizePair,extent]
    ring

theorem notice_segment (b : Book) (p : Positions (Fin n)) (len i : ℕ) :
    notices b p len i = 20*segment b p len i + 51*len + 1 := by
  induction len generalizing i with
  | zero => simp [notices,segment_zero]
  | succ len ih =>
    rw [notices,ih,segment_step]
    simp only [noticeCost,fee,sizePair,extent]
    omega

theorem paperwork_width (b : Book) (xs : List (Fin n)) :
    paperwork b xs = 15*width b xs + 55*xs.length + 1 := by
  induction xs with
  | nil => simp [paperwork,width]
  | cons x xs ih =>
    rw [paperwork,ih,List.length_cons]
    simp only [width,List.map_cons,List.sum_cons,extent,disableCost]
    omega

theorem workload_le (same : width b (sequenceOf p h) = width b (sequenceOf z h))
    (F : Funds S) (cap : ℕ) :
    workload F b p z h cap ≤
      (4*F.price+68)*width b (sequenceOf z h) + cap + 420*(h+1) + 2*F.price*h*h := by
  have charge : (4*F.price+33)*segment b p h (0+1) ≤
      (4*F.price+33)*width b (sequenceOf z h) := by
    apply Nat.mul_le_mul_left
    rw [← same,width_segment,segment_step]
    exact Nat.le_add_left _ _
  rw [workload,cost_segment,zero_add,overheads,notice_segment,paperwork_width,← width_segment]
  rw [show 4*F.price+68 = 4*F.price+33+35 by omega,Nat.add_mul (4*F.price+33)]
  have size : (sequenceOf z h).length = 2*(h+1) := by simp [sequenceOf]
  simp only [zero_add] at charge ⊢
  omega

end GMP.Panels.Commit
