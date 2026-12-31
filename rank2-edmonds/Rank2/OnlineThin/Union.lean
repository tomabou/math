import Rank2.OnlineThin.Charge

set_option autoImplicit false
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Address J]

def addList (s : Finset J) : List J → Run (Finset J)
  | [] => .step s 8
  | i::l => chain (addFresh i s) (fun t => addList t l)

theorem addList_ok [DecidableEq J] (s : Finset J) (l : List J) :
    (addList s l).val = s ∪ l.toFinset ∧
    (addList s l).work ≤ l.length*(48*(s.card+l.length+1))+8 ∧
    (addList s l).peak = 0 := by
  induction l generalizing s with
  | nil => simp [addList,Run.step]
  | cons i l ih =>
    obtain ⟨hv,hw,hp⟩ := ih (insert i s)
    simp only [addList,chain,addFresh_eq,hv,hp,List.length_cons]
    refine ⟨by ext; simp,?_,by simp [addFresh]⟩
    have hs := Finset.card_insert_le i s
    have he := Nat.mul_le_mul_left l.length
      (show 48*((insert i s).card+l.length+1) ≤ 48*(s.card+(l.length+1)+1) by omega)
    have h : (addFresh i s).work = 16*s.card+8+16 := by
      simp [addFresh,(member_ok i s).2.1]
    rw [h,Nat.succ_mul l.length]
    omega

def merge (s t : Finset J) := chain (orderedRun t) (addList s)

def unionBill (s t : Finset J) := (s.card+t.card+1)^2

theorem merge_ok [DecidableEq J] (s t : Finset J) :
    (merge s t).val = s ∪ t ∧
    (merge s t).work ≤ listCost 1 (unionBill s t) ∧ (merge s t).peak = 0 := by
  obtain ⟨hv,hw,hp⟩ := orderedRun_ok t
  obtain ⟨hs,ht,hh⟩ := addList_ok s (ordered t)
  simp only [merge,chain,hv,hs,hh,hp,ordered_toFinset,max_self,true_and,and_true]
  rw [length_ordered] at ht
  have ha : t.card ≤ unionBill s t := by unfold unionBill;nlinarith
  have hb : t.card*(s.card+t.card+1) ≤ unionBill s t := by unfold unionBill;nlinarith
  have hl : 1 ≤ Online.limit (unionBill s t) := by unfold Online.limit;omega
  have hu := Nat.mul_le_mul (limit_mono ha) ha
  have hr := Nat.mul_le_mul_right (unionBill s t) hl
  rw [Nat.mul_left_comm t.card] at ht
  rw [Nat.mul_assoc 256] at hw
  rw [listCost,Nat.one_mul,Nat.mul_succ,Nat.mul_assoc 512]
  omega


theorem merge_quadratic [DecidableEq J] (s t : Finset J) :
    (merge s t).work ≤ 1024*(s.card+t.card+1)^2 := by
  obtain ⟨hv,hw,_⟩ := orderedRun_ok t
  obtain ⟨_,ht,_⟩ := addList_ok s (ordered t)
  simp only [merge,chain,hv]
  rw [length_ordered] at ht
  have hl : Online.limit t.card ≤ t.card+2 := Nat.add_le_add_right (Nat.log_le_self ..) _
  nlinarith [Nat.mul_le_mul_right t.card hl]

end Rank2.OnlineThin

