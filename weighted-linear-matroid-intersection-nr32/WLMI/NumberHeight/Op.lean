import WLMI.NumberHeight.Protection
import WLMI.ThreadBits.Laws

/-! # Realizing a typed operand check on either scalar machine -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}
open History
open Twin (tree instruction)
open ThreadBits (Machine Laws)
variable {C : Machine K} {o : Op X Y} {ι : Design.Name → Fin k} {z : Fin k → ℕ}

theorem cost_bound {x : ℝ} (h : RealHeight x b) : costReal x ≤ 2^b := by
  obtain ⟨q,rfl,hu⟩ := h
  rw [costReal_cast]
  exact magnitude_le.mpr hu

theorem CheckOp.realize (L : Laws C) {x : X.val K N} (hx : CheckOp C.g N b o x) :
    C.safe b (.atom (instruction (o.scalar (K:=K) (N:=N)))) ((X.rel C.link N).repr x) := by
  cases o with
  | kinv => exact C.invert (C.bound hx (show x = x from rfl))
  | kmul =>
    apply C.multiply
    exact .inl (C.bound hx (show x.1 = x.1 from rfl))
  | times =>
    apply L.numeric rfl
    exact min_le_of_right_le (cost_bound hx)
  | recip =>
    apply L.numeric rfl
    exact cost_bound hx
  | mul =>
    apply L.numeric rfl
    exact min_le_of_left_le hx
  | _ => exact C.free rfl

end WLMI.NumberHeight
