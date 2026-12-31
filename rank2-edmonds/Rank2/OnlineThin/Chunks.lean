import Rank2.OnlineThin.Charge

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


def divideParts (n : ℕ) : ℕ → (l : List J) → l.Nodup → Run (List (Finset J))
  | 0,_,_ => .step [] 8
  | d+1,l,hl =>
    let t := l.take n
    let next := divideParts n d (l.drop n) hl.drop
    let s : Finset J := ⟨t,hl.take⟩
    ⟨s :: next.val,next.work+32*(t.length+1),0⟩

variable [DecidableEq J]

theorem divideParts_ok (n d : ℕ) (l : List J) (hl : l.Nodup) :
    (divideParts n d l hl).val = portions n d l ∧
    (divideParts n d l hl).work ≤ 32*(l.length+d)+8 ∧
    (divideParts n d l hl).peak = 0 := by
  induction d generalizing l with
  | zero => simp [divideParts,Run.step,portions]
  | succ d ih =>
    obtain ⟨hv,hw,_⟩ := ih (l.drop n) hl.drop
    rw [List.length_drop] at hw
    simp only [divideParts,portions,hv,List.length_take,List.cons.injEq,and_true]
    exact ⟨by ext i; rw [List.mem_toFinset]; rfl,by omega⟩

variable [Address J] [Fintype J]
noncomputable def chunks (J : Type) [DecidableEq J] [Fintype J] [Address J] (n : ℕ) :
    List (Finset J) :=
  portions n (Fintype.card J/n+1) (ordered Finset.univ)

omit [DecidableEq J] in
theorem split_size (hn : 0 < n) :
    (ordered (Finset.univ : Finset J)).length ≤ n * (Fintype.card J/n+1) := by
  rw [length_ordered,Finset.card_univ]
  exact split_bound _ _ hn

theorem chunks_spec (hn : 0 < n) :
    total (chunks J n) = Finset.univ ∧ (chunks J n).length ≤ Fintype.card J/n+1 ∧
      ∀ T ∈ chunks J n, T.card ≤ n := by
  obtain ⟨hu,hm,he,_⟩ := apportioned _ (split_size (J:=J) hn)
  exact ⟨hu.trans (ordered_toFinset _),hm.le,he⟩

variable [Listing J]

def splitRun (J : Type) [Address J] [Listing J] (n : ℕ) : Run (List (Finset J)) :=
  let l := Listing.make (I:=J) ()
  let c := lengthRun l.val
  let s := divideParts n (c.val/n+1) l.val Listing.sorted.nodup
  ⟨s.val,l.work+c.work+s.work+16,0⟩

theorem splitRun_ok (n : ℕ) :
    (splitRun J n).val = chunks J n ∧
    (splitRun J n).work ≤ listCost (Listing.fee J+1) (Fintype.card J+1) ∧
    (splitRun J n).peak = 0 := by
  let l := Listing.make (I:=J) ()
  have he : l.val.length = Fintype.card J := Listing.length
  have hm := Listing.work (I:=J)
  rw [Listing.length] at hm
  have hv : l.val = ordered Finset.univ := Listing.order
  obtain ⟨ht,hw,_⟩ := divideParts_ok n (Fintype.card J/n+1) l.val Listing.sorted.nodup
  rw [he] at hw
  have hq : l.work ≤ listCost (Listing.fee J) (Fintype.card J+1) := by
    apply hm.trans
    unfold listCost
    gcongr
    exact limit_mono (by omega)
    omega
  have hdiv := Nat.div_le_self (Fintype.card J) n
  have hrate := Nat.mul_le_mul_right (Fintype.card J+1+1)
    (show 1 ≤ Online.limit (Fintype.card J+1) by unfold Online.limit;omega)
  simp only [splitRun,lengthRun_eq,Listing.length,Run.step,and_true]
  refine ⟨ht.trans (congrArg (portions _ _) hv),?_⟩
  unfold l listCost at hq
  unfold listCost
  unfold l at hw
  rw [Nat.succ_mul (Listing.fee J),Nat.mul_assoc 512]
  rw [Nat.mul_assoc 512] at hq
  omega

end Rank2.OnlineThin

