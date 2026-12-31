import Rank2.Online.Cartesian

/-! Optional, disjoint union and Cartesian product addresses. The empty
product case tests the guards and allocates no intermediate range. -/
set_option autoImplicit false
namespace Rank2.Online.Listing
variable (I J : Type) [Address I] [Address J] [Listing I] [Listing J]

def optionRows (_ : Unit) : Run (List (Option I)) :=
  let x := make (I:=I) ()
  let y := onto some [] x.val
  ⟨none :: y.val,16+x.work+y.work,0⟩

theorem option_val : (optionRows I ()).val = none :: (make (I:=I) ()).val.map some := by
  simp only [optionRows,(onto_ok _ _ _).1,List.append_nil]

instance option : Listing (Option I) where
  fee := fee I + 1
  empty := false
  make := optionRows I
  test := by simp [option_val]
  sorted := by rw [option_val];exact sorted.option
  all := by
    rw [option_val]
    rintro (_|i)
    · exact .head _
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (all i))
  work := by
    rw [option_val,List.length_cons,List.length_map,listCost_plus]
    have h := work (I:=I)
    have hn := h.trans (listCost_mono _ (Nat.le_add_right _ 1))
    have he := listCost_extra ((make (I:=I) ()).val.length+1)
    simp only [optionRows,(onto_ok _ _ _).2.1]
    omega
  peak := rfl

def sumRows (_ : Unit) : Run (List (I ⊕ J)) :=
  let x := make (I:=I) ()
  let y := make (I:=J) ()
  let s := onto Sum.inr [] y.val
  let t := onto Sum.inl s.val x.val
  ⟨t.val,32+x.work+y.work+s.work+t.work,0⟩

theorem sum_val : (sumRows I J ()).val =
    (make (I:=I) ()).val.map Sum.inl ++ (make (I:=J) ()).val.map Sum.inr := by
  simp only [sumRows,(onto_ok _ _ _).1,List.append_nil]

instance sum : Listing (I ⊕ J) where
  fee := fee I + fee J + 1
  empty := empty I && empty J
  make := sumRows I J
  test := by
    simp only [Bool.and_eq_true,test,sum_val,List.append_eq_nil_iff,List.map_eq_nil_iff]
  sorted := by rw [sum_val];exact sorted.sum sorted
  all := by
    rw [sum_val]
    rintro (i|j)
    · exact List.mem_append_left _ (List.mem_map_of_mem (all i))
    exact List.mem_append_right _ (List.mem_map_of_mem (all j))
  work := by
    rw [sum_val,List.length_append,List.length_map,List.length_map,listCost_plus,listCost_plus]
    have hx := (work (I:=I)).trans (listCost_mono _
      (Nat.le_add_right _ (make (I:=J) ()).val.length))
    have hy := (work (I:=J)).trans (listCost_mono _
      (Nat.le_add_left _ (make (I:=I) ()).val.length))
    have he := listCost_extra ((make (I:=I) ()).val.length + (make (I:=J) ()).val.length)
    simp only [sumRows,(onto_ok _ _ _).2.1]
    omega
  peak := rfl

def prodRows (_ : Unit) : Run (List (I × J)) :=
  if empty I || empty J then .step [] 16 else
    let x := make (I:=I) ()
    let y := make (I:=J) ()
    let t := rows y.val x.val
    ⟨t.val,24+x.work+y.work+t.work,0⟩

theorem prod_val : (prodRows I J ()).val =
    (make (I:=I) ()).val ×ˢ (make (I:=J) ()).val := by
  unfold prodRows
  split
  · rename_i h
    simp only [Bool.or_eq_true,test] at h
    rcases h with h|h <;> simp [h,Run.step]
  exact (rows_ok _ _).1

instance prod : Listing (I × J) where
  fee := fee I + fee J + 1
  empty := empty I || empty J
  make := prodRows I J
  test := by
    simp only [Bool.or_eq_true,test,prod_val,← List.length_eq_zero_iff,
      List.length_product,Nat.mul_eq_zero]
  sorted := by rw [prod_val];exact sorted.prod sorted
  all := by
    rw [prod_val]
    exact fun i => List.mem_product.mpr ⟨all i.1,all i.2⟩
  work := by
    rw [prod_val,List.length_product,listCost_plus,listCost_plus]
    have he := listCost_extra ((make (I:=I) ()).val.length * (make (I:=J) ()).val.length)
    unfold prodRows
    split
    · simp only [Run.step]
      omega
    · rename_i h
      simp only [Bool.or_eq_true,test,← List.length_eq_zero_iff] at h
      have hi : 0 < (make (I:=I) ()).val.length := by omega
      have hj : 0 < (make (I:=J) ()).val.length := by omega
      have hn := Nat.le_mul_of_pos_right (make (I:=I) ()).val.length hj
      have hm := Nat.le_mul_of_pos_left (make (I:=J) ()).val.length hi
      have hx := (work (I:=I)).trans (listCost_mono _ hn)
      have hy := (work (I:=J)).trans (listCost_mono _ hm)
      simp only [(rows_ok _ _).2.1]
      omega
  peak := by unfold prodRows;split <;> rfl

end Rank2.Online.Listing
