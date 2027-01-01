import GeneralMatching.Directed.Feasibility

/-! 輸送に用いる表の深さ、容量、価格の目的値。 -/
namespace GM.Directed
open WM WM.Machine WM.Machine.Code
open WM.Flow (Changes)
noncomputable section

def revenue (d : Changes) (p : Price) : Weight :=
  (demand d (fun v => (p v).1),demand d (fun v => (p v).2))

def level (H q : ℕ) := H + (Direct.params ℝ (4*room q)).1

theorem level_spec (H q : ℕ) :
    H ≤ level H q ∧ 4*room q ≤ 2^level H q ∧ 2^level H q ≤ (2^H*800000)*(q+1) := by
  obtain ⟨a,b⟩ := Direct.params_spec ℝ (4*room q)
  have c := a.cap
  rw [a.size] at b c
  refine ⟨Nat.le_add_right ..,b.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)),?_⟩
  rw [level,pow_add,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  unfold room at *
  omega

namespace P

def level (H : ℕ) : Code ℝ (Directed.level H) :=
  (nat H).binary (((nat 4).binary room .mulI).seq Direct.P.params).fst .plusI

theorem level_time (H q : ℕ) :
    (level H).time q ≤ 4*H + 4000*q + 1800 := by
  have hp := Direct.P.params_time (W:=ℝ) (4*Directed.room q)
  have hr := room_time q
  unfold level
  scalar_time
  simp only [nat_time, Directed.room] at *
  omega

end P
end
end GM.Directed
