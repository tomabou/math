import Rank2.OnlinePack.Cursor

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePack
open Online Online.Ordinal
open Forest Forest.Circuit Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {α : Type} {u s v t p : ℕ} {l : List (Test α)}

def tape : ℕ → Cursor α → Run (List (Circuit.Step α))
  | 0,_ => .step [] 8
  | n+1,v =>
    let a := step v
    let r := tape n a.2
    .step (a.1 :: r.val) (r.work+64)

theorem tape_ok (n : ℕ) (v : Cursor α) :
    (tape n v).val = (pad (code v) n).take n ∧
    (tape n v).work = 8+64*n ∧ (tape n v).peak = 0 := by
  induction n generalizing v with
  | zero => simp [tape,Run.step]
  | succ n ih =>
    obtain ⟨he,hw,-⟩ := ih (step v).2
    simp only [tape,Run.step,he,hw]
    refine ⟨?_,by omega,trivial⟩
    rcases advance v with ⟨h,f⟩|h
    · simp only [f,pad,h,List.length_nil,List.nil_append,Nat.sub_zero]
      rw [List.replicate_succ,List.take_succ_cons]
    rw [h,pad,pad,List.length_cons,Nat.succ_sub_succ_eq_sub,List.cons_append,
      List.take_succ_cons]

def instructions (l : List (Test α)) (u : ℕ) : Run (Array (Circuit.Step α)) :=
  let s := tape u (.jobs l)
  let a := drain #[] s.val
  .step a.val (s.work+a.work+24)

theorem instructions_ok (l : List (Test α)) (u : ℕ) :
    (instructions l u).val.toList = (pad (compile l) u).take u ∧
      (instructions l u).work ≤ 128*(u+1) ∧ (instructions l u).peak = 0 := by
  have h := tape_ok u (Cursor.jobs l)
  have ha := drain_spec #[] (tape u (.jobs l)).val
  have hl : (tape u (.jobs l)).val.length ≤ u := by rw [h.1];exact List.length_take_le ..
  simp only [instructions,Run.step,ha.1,ha.2.1,h.2.1,Array.toList_empty,List.nil_append]
  exact ⟨h.1,by omega,trivial⟩

theorem instructions_length (l : List (Test α)) (u : ℕ) :
    (instructions l u).val.size = u := by
  rw [← Array.length_toList,(instructions_ok l u).1,List.length_take]
  simp only [pad,List.length_append,List.length_replicate]
  omega

def create (l : List (Test α)) (u : ℕ) : Run (Vector (Circuit.Step α) u) :=
  let r := instructions l u
  .step ⟨r.val,instructions_length l u⟩ (r.work+8)

theorem creates (l : List (Test α)) (u : ℕ) (i : Fin u) :
    (create l u).val.get i = schedule (compile l) u i := by
  have hs := instructions_length l u
  change (instructions l u).val[i.val]'(hs.symm ▸ i.isLt) = _
  rw [← Array.getElem_toList]
  simp only [(instructions_ok l u).1,List.getElem_take,schedule,List.get_eq_getElem]

end Rank2.OnlinePack

