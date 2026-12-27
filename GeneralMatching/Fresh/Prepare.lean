import GeneralMatching.Fresh.Program
import GeneralMatching.Core.Link

/-! 読取りのための全ての演算を含めて、準備時間を一試行の上界の行数倍で抑える。 -/
namespace GM.Fresh
open WM WM.Machine WM.Machine.Code
noncomputable section
open scoped BigOperators
variable {G J : Graph} {p : Near.Plan} {H n B : ℕ} {ε C : ℝ} {c : Cleanup}
  {X : Type} {K : Schedule.Kernel X Unit} {I : Schedule.Invariant X Unit}

theorem prepare_unit (h : Normal J) (H : ℕ) :
    let n := depthFor H J.n J.m
    500*((2*J.n+J.m)+1)*(Coins.digits J+1) +
      20000*(J.n+J.m+2)+100 ≤ Cleanup.extra n := by
  let n := depthFor H J.n J.m
  have size := h.instance_ok.limits H
  have cap : dimension J.n J.m ≤ 2^n := size.size.capacity
  unfold dimension at cap
  have d : Coins.digits J + 1 ≤ 40*(n+1) := by
    have : Coins.digits J ≤ 40*n := size.digits
    omega
  have w : 2*J.n+J.m+1 ≤ 2^n := by omega
  have a := Nat.mul_le_mul w d
  rw [Nat.mul_comm (2^n)] at a
  have b := Nat.le_mul_of_pos_left (2^n) (by omega : 0 < n+1)
  change _ ≤ Cleanup.extra n
  unfold Cleanup.extra
  simp only [Nat.mul_assoc] at a ⊢
  omega

/-- 9 は外側の入力を二つの目的に配るコードの費用。 -/
def cost (K : Schedule.Kernel X Unit) (J : Graph) (r : Stream) :=
  (P.core K).time (J.input,false) ((),r) + 9

theorem cost_le (h : Normal J) (u : Cleanup.extra (depthFor H J.n J.m) ≤ B)
    (K : Schedule.Kernel X Unit) (r : Stream) :
    cost K J r ≤ (Schedule.P.program K).time (J.input,Coins.tape (cells J r)) () +
      (Phase.fuel J.n+1)*B := by
  have a := P.core_time K J.input ((),r)
  rw [shape_eq,read_eq] at a
  have b := P.read_time (Phase.fuel J.n) (2*J.n+J.m) (Coins.digits J) r
  have d := P.shape_time J.input
  change P.shape.time J.input ≤ 20000*(J.n+J.m+2) at d
  have q := Nat.mul_le_mul_left (Phase.fuel J.n+1) ((prepare_unit h H).trans u)
  rw [show 500*(Phase.fuel J.n+1)*(2*J.n+J.m+1)*(Coins.digits J+1) =
    (Phase.fuel J.n+1)*(500*(2*J.n+J.m+1)*(Coins.digits J+1)) by ring] at b
  have extra := Nat.le_mul_of_pos_left (20000*(J.n+J.m+2)+100)
    (Nat.succ_pos (Phase.fuel J.n))
  rw [Nat.add_assoc _ _ 100,Nat.mul_add _ _ (_+100)] at q
  unfold cost
  dsimp only at a
  rw [Nat.succ_eq_add_one] at extra
  omega

end
end GM.Fresh
