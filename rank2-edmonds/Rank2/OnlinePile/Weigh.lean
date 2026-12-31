import Rank2.Forest.Compiler

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Forest Forest.Circuit
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {α : Type}

def len : List α → Run ℕ
  | [] => .step 0 8
  | _::l => let q := len l; .step (q.val+1) (q.work+8)

theorem len_ok (l : List α) : (len l).val = l.length ∧ (len l).work = 8*l.length+8 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih => simp only [len,Run.step,ih.1,ih.2,List.length_cons,true_and];omega

def terms : List (Term α) → Run ℕ
  | [] => .step 0 8
  | i::l =>
    let q := len i.factors
    let r := terms l
    .step (q.val+2+r.val) (q.work+r.work+12)

theorem terms_ok (x : Circuit.Sum α) :
    (terms x.terms).val = x.weight ∧ (terms x.terms).work ≤ 16*x.weight+8 := by
  obtain ⟨l⟩ := x
  simp only [Circuit.Sum.weight]
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    simp only [terms,Run.step,(len_ok i.factors).1,(len_ok i.factors).2,ih.1,
      List.map_cons,List.sum_cons]
    have hi : Term.weight i = i.factors.length+2 := rfl
    omega

def parts : List (Circuit.Sum α) → Run ℕ
  | [] => .step 0 8
  | i::l =>
    let q := terms i.terms
    let r := parts l
    .step (q.val+1+r.val) (q.work+r.work+12)

theorem parts_ok (l : List (Circuit.Sum α)) :
    (parts l).val = Circuit.size l ∧ (parts l).work ≤ 32*Circuit.size l+8 := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    have hi : Circuit.size (i::l) = i.weight+1+Circuit.size l := rfl
    have h := terms_ok i
    simp only [parts,Run.step,hi,h.1,ih.1,true_and]
    omega

def weigh : List (Test α) → Run ℕ
  | [] => .step 0 8
  | i::l =>
    let q := parts i.first
    let r := parts i.second
    let t := weigh l
    .step (3+q.val+r.val+t.val) (q.work+r.work+t.work+16)

theorem weigh_ok (l : List (Test α)) :
    (weigh l).val = weight l ∧ (weigh l).work ≤ 32*weight l+8 ∧ l.length ≤ weight l := by
  induction l with
  | nil => exact ⟨rfl,le_rfl,le_rfl⟩
  | cons i l ih =>
    have hi : weight (i::l) = 3+Circuit.size i.first+Circuit.size i.second+weight l := rfl
    have h := parts_ok i.first
    have g := parts_ok i.second
    simp only [weigh,Run.step,hi,h.1,g.1,ih.1,List.length_cons,true_and]
    omega

end Rank2.OnlinePile

