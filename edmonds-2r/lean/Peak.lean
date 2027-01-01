import Interface
import Layer
import RankBounds

/-! # Explicit bounds for the heights in the working field

Each activation layer sends the smaller displacement bound into its
caller. The larger peak bound accounts for its intermediate scalars.
Keeping these bounds separate gives degree 44 in the dimension and
linear dependence on input and grid heights.
-/

set_option autoImplicit false
namespace SymbolicRank

/-- Combined peak for rank improvement and three-value compression. -/
def workHeight (N B L : ℕ) :=
  let Y := scalarOut N L
  hRank N B Y (scalarHeight N (entryHt N B Y) L) +
    hShort N (B + L + pointHt N Y)

namespace Peak
open Activation

/-- One factor for a dense translation of the centre. -/
def lift (N u : ℕ) := (N+1)^10 * u

theorem le_lift (N u : ℕ) : u ≤ lift N u :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos N))

theorem lift_mono (N : ℕ) {u v : ℕ} (h : u ≤ v) : lift N u ≤ lift N v :=
  Nat.mul_le_mul_left _ h

theorem lift_scale (N : ℕ) {u c v : ℕ} (h : u ≤ c * v) :
    lift N u ≤ c * lift N v := by
  apply (lift_mono N h).trans
  rw [lift,lift,mul_left_comm]

theorem move_eq (N u : ℕ) : moveHeight N u = 10^8 * lift N (u+1) := by
  rw [moveHeight,lift,mul_assoc]

theorem width_le (N L Y : ℕ) : width L Y + 1 ≤ output N L Y :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos N)).trans (Nat.le_add_left _ 1)

theorem translate_eq (N B L Y : ℕ) :
    translated N B L Y = 10^8 * lift N (B + output N L Y + 1) :=
  move_eq _ _

/-- The next solver receives the network at the current centre.
The terminal probes do not apply another translation. -/
theorem request_bound (N B L Y : ℕ) :
    request N B L Y + Y + 1 ≤ 10^9 * lift N (B + output N L Y + 1) := by
  have lo := le_lift N (B + output N L Y + 1)
  have w := width_le N L Y
  unfold width at w
  rw [request,probeHt,translate_eq]
  omega

/-- A line search uses one further translation, but does not pass that
larger bound to the next solver. -/
theorem peak_bound (N B L Y H : ℕ) :
    peak N B L Y H ≤ H + 10^17 * lift N (lift N (B + output N L Y + 1)) := by
  let u := B + output N L Y + 1
  have lo := le_lift N u
  have hi := le_lift N (lift N u)
  have w := width_le N L Y
  have l : L ≤ width L Y := by unfold width; omega
  have a : translated N B L Y + width L Y + 1 ≤ (10^8+1) * lift N u := by
    rw [translate_eq]
    unfold u at *
    omega
  have line := lift_scale N a
  rw [peak,testHt,probeHt,lineHt,move_eq]
  rw [translate_eq] at line ⊢
  unfold u at *
  omega

theorem tiny_bound (N B L : ℕ) :
    hTiny N B L ≤ 10^26 * lift N (B + tinyOut N L + 1) := by
  have lo := le_lift N (B + tinyOut N L + 1)
  have w : tinyWidth L ≤ tinyOut N L := by
    unfold tinyWidth tinyOut
    ring_nf
    omega
  unfold hTiny Tiny.localHeight Tiny.translated Tiny.starting
  rw [move_eq N,moveHeight]
  omega

theorem middle_bound (N B L : ℕ) :
    midHeight N B L ≤ 10^36 * lift N (lift N (B + intermediate N L + 1)) := by
  have req := lift_scale N (request_bound N B L (tinyOut N L))
  have mid := tiny_bound N (request N B L (tinyOut N L)) L
  rw [midHeight,intermediate]
  apply (peak_bound ..).trans
  omega

theorem scalar_bound (N B L : ℕ) :
    scalarHeight N B L ≤ 10^46 * lift N (lift N (lift N (B + scalarOut N L + 1))) := by
  have req := lift_scale N (lift_scale N (request_bound N B L (intermediate N L)))
  have mid := middle_bound N (request N B L (intermediate N L)) L
  have hi := le_lift N (lift N (lift N (B + output N L (intermediate N L) + 1)))
  rw [scalarHeight,scalarOut]
  apply (peak_bound ..).trans
  omega

/-- The displacement is built from grid scalars, independently of the
height of the input coefficients. -/
theorem output_bound (N B L : ℕ) :
    B + scalarOut N L + L + 1 ≤ 16 * (N+1)^4 * (B+L+1) := by
  unfold scalarOut intermediate output used width tinyOut
  ring_nf
  omega

/-- The arrays rebuilt in one rank pass and in the final shortening
step gain at most ten powers of the dimension. -/
theorem rank_bound (N B Y L : ℕ) :
    entryHt N B Y + B + Y + 1 + hShort N (B + L + pointHt N Y) ≤
      10^7 * lift N (B + Y + L + 1) := by
  unfold entryHt RankLoop.arraysHt RankLoop.valueHt hEntry hFactor hEval hElim hShort pointHt lift
  ring_nf
  omega

theorem all_bound (N B L : ℕ) :
    workHeight N B L ≤
      10^54 * lift N (lift N (lift N (lift N (B + scalarOut N L + L + 1)))) := by
  let Y := scalarOut N L
  let U := B + Y + L + 1
  let E := entryHt N B Y
  have rank : E + B + Y + 1 + hShort N (B + L + pointHt N Y) ≤ 10^7 * lift N U :=
    rank_bound N B Y L
  have ent : E + Y + 1 ≤ 10^7 * lift N U := by omega
  have hi := lift_scale N (lift_scale N (lift_scale N ent))
  have a := le_lift N (lift N U)
  have b := le_lift N (lift N (lift N U))
  have c := le_lift N (lift N (lift N (lift N U)))
  have sc : scalarHeight N E L ≤ 10^46 * lift N (lift N (lift N (E + Y + 1))) :=
    scalar_bound N E L
  change scalarHeight N E L + E + B + Y + 1 + hShort N (B + L + pointHt N Y) ≤
    10^54 * lift N (lift N (lift N (lift N U)))
  omega

end Peak

open Peak

/-- Explicit peak height in terms of dimension, input height and grid height. -/
theorem workHeight_bound (N B L : ℕ) :
    workHeight N B L ≤ 10^60 * (N+1)^44 * (B+L+1) := by
  apply (all_bound N B L).trans
  have out := output_bound N B L
  have raised := lift_mono N (lift_mono N (lift_mono N (lift_mono N out)))
  apply (Nat.mul_le_mul_left _ raised).trans
  unfold lift
  generalize N+1 = t
  calc
    _ = 16 * 10^54 * t^44 * (B+L+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- One budget for the program, grid inputs and a final unit of slack. -/
def degreeBound (N : ℕ) := 10^64 * (N+1)^47

theorem degreeBound_ok {m N : ℕ} (h : m ≤ N) :
    workHeight N 1 (gridSize m) + gridSize m + 1 ≤ degreeBound N := by
  have g := gridSize_bound h
  have p : 1 ≤ (N+1)^3 := Nat.pow_pos (Nat.succ_pos N)
  have l : 1 + gridSize m + 1 ≤ 258 * (N+1)^3 := by omega
  have w := (workHeight_bound N 1 (gridSize m)).trans (Nat.mul_le_mul_left _ l)
  have eq (t : ℕ) : 10^60 * t^44 * (258 * t^3) = 258 * 10^60 * t^47 := by ring
  rw [eq] at w
  have hi : (N+1)^3 ≤ (N+1)^47 := Nat.pow_le_pow_right (Nat.succ_pos N) (by decide)
  rw [degreeBound]
  omega

end SymbolicRank
