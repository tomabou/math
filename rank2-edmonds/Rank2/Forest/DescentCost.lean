import Rank2.Forest.Rise

/-! One cost per varying axis and assigned link at each depth. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Circuit

variable {m n s : ℕ} {I : Type} [Fintype I] {N : Node m I} {L : Capacity}

def cost (L : Capacity) (n s r : ℕ) := (12000*(n+s+1)*r)*L.rate

theorem leaf_cost (N : Node m I) (L : Capacity) (s : ℕ) (hm : 0 < N.mass) :
    3*L.rate + leafW L s (Fintype.card I) ≤ cost L 0 s N.mass := by
  have hi : Fintype.card I ≤ N.mass := by unfold Node.mass; omega
  unfold leafW Job.work cost
  simp only [←Nat.add_mul]
  refine Nat.mul_le_mul_right _ ?_
  have hh := Nat.mul_le_mul_left (s+1) hi
  nlinarith

theorem step_cost (L : Capacity) (N : Node m I) (hm : 0 < N.mass) :
    3*L.rate + (descendW L N + riseW L N) ≤ (12000*N.mass)*L.rate := by
  have hi : Fintype.card I ≤ N.mass := by unfold Node.mass; omega
  have hc := N.width
  have he : count N.area ≤ 1024*N.mass := by omega
  have hr : riseW L N ≤ 7*((1024*N.mass+1)*L.rate) := blendW_le he
  refine (Nat.add_le_add_left (Nat.add_le_add_left hr _) _).trans ?_
  unfold descendW
  rw [← Nat.mul_assoc 7]
  simp only [←Nat.add_mul]
  apply Nat.mul_le_mul_right
  omega

theorem recursion_cost (L : Capacity) (N : Node m I) (f : I → Bool) (hm : 0 < N.mass) (n s : ℕ) :
    3*L.rate + (descendW L N + (cost L n s (N.left f).mass +
      (cost L n s (N.right f).mass + riseW L N))) ≤ cost L (n+1) s N.mass := by
  have h := Nat.add_le_add_left (step_cost L N hm)
    (cost L n s (N.left f).mass + cost L n s (N.right f).mass)
  have he : cost L n s (N.left f).mass + cost L n s (N.right f).mass +
      12000*N.mass*L.rate = cost L (n+1) s N.mass := by
    rw [cost,cost,←Nat.add_mul,←Nat.mul_add,N.mass_split,cost]
    ring
  exact le_trans (by omega) (h.trans_eq he)

end Rank2.Forest.Secant
