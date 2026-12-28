import GMP.Time.Search.Moment

/-!
# Basic side and raw address decoding
-/

namespace GMP.Search

namespace Names

open Ordered.Input

theorem num_decode {n m i : ℕ} (pos : 0 < i) (small : i < Tree.capacity n m) :
    num (decode n m i) = i := by
  unfold decode
  unfold Tree.capacity at small
  dsimp only
  split
  · simp only [num,Tree.inputId]
    cases h : ((i-1)%2 == 1) <;> simp at h ⊢ <;> omega
  split
  · simp [num,Tree.rootId]
    omega
  simp only [num,aux,Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  cases h : ((i-1-(2*m+n))%2 == 1) <;> simp at h ⊢ <;> omega

end Names

namespace Frozen

open GMP.Graphic GMP.Cost Cuts Names Ordered.Input UMP.HI

abbrev Size := ℕ × ℕ
abbrev Rows := Array Tree.Row

def side (z : (Size × Rows) × ℕ) : Run Bool :=
  let n := z.1.1.1
  let m := z.1.1.2
  Cost.bind (Cost.mul 2 m) fun l =>
  branch (Cost.le z.2 l)
    (fun _ => Cost.bind (Cost.read z.1.2 z.2 Tree.blank) fun row => ret row.1)
    (fun _ =>
      Cost.bind (Cost.add l n) fun a =>
      branch (Cost.le z.2 a) (fun _ => ret true)
        (fun _ => Cost.bind (Cost.sub z.2 a) fun j =>
          Cost.bind (Cost.mod j 2) fun d =>
          Cost.eq d 0))

theorem side_checked : Expr Bit side := by certify_cost

def part (n m : ℕ) (r : Rows) (i : ℕ) :=
  if i ≤ 2*m then (Tree.row r i).1 else
    if i ≤ 2*m+n then true else decide ((i-(2*m+n))%2=0)

theorem side_eq (n m : ℕ) (r : Rows) (i : ℕ) :
    let u := side (((n,m),r),i)
    u.1 = part n m r i ∧ u.2 ≤ 13 := by
  by_cases a : i ≤ 2*m <;> by_cases b : i ≤ 2*m+n <;>
    simp [side,part,Tree.row,Cost.mul,Cost.add,Cost.sub,Cost.mod,Cost.eq,Cost.le,Cost.bind,
      Cost.read,branch,ret,a,b]
  rfl

variable {n m : ℕ} {x : Node n m} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {r : Rows}

theorem part_eq (h : Tree.Chart G s r) (x : Node n m) :
    part n m r (num x) = (config G.matrix s).base x := by
  rcases x with ⟨i,b⟩|z|⟨i,b⟩
  · rw [part,num,ite_eq_left (Tree.inputId_bounds _).2]
    by_cases e : i ∈ s
    · rw [h.selected _ (Instance.mem_positions.mpr e)]
      simp [config,Reverse.setup,e]
    rw [h.other _ (mt Instance.mem_positions.mp e)]
    simp [config,Reverse.setup,e]
  · obtain ⟨lo,hi⟩ := Tree.rootId_bounds m z
    rw [part,num,ite_eq_right lo.not_ge,ite_eq_left hi]
    rfl
  have l : 2*m+n < aux n m i.val b := by unfold aux; omega
  rw [part,num,ite_eq_right (show ¬ aux n m i.val b ≤ 2*m by omega),ite_eq_right l.not_ge]
  cases b <;> simp only [config,Reverse.setup,aux,Bool.toNat_false,Bool.toNat_true]
  · exact decide_eq_false (by omega)
  exact decide_eq_true (by omega)

theorem input_iff (A : UMP.PairMatrix Bit n m) (s : UMP.Selection m) (x : Node n m) :
    x ∈ (config A s).input ↔ num x ≤ 2*m := by
  rw [← Names.real_iff A s]
  rcases x with ⟨i,b⟩|z|⟨i,b⟩
  · exact iff_of_true (Reverse.mem_input i b) rfl
  all_goals simp [config,Reverse.setup]

end Frozen
end GMP.Search
