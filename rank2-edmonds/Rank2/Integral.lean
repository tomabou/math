import Rank2.FastSpec
import OAI.LinearAlgebra.MatrixExponent.Integral.UpperBound

/-!
The only connection to the external formal development is through an
integer tensor identity and its numerical dimensions. The operations,
their order, their cost and the peak height are from this project's `Code`.
-/
set_option autoImplicit false
namespace Rank2.MM
open OAI.LinearAlgebra.MatrixExponent

theorem fast {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : Rectangle.U a b c < s) : Speed a b c s := by
  obtain ⟨d,i,j,k,r,hd,hi,hj,hk,hr,hprice⟩ := Integral.witness ha hb hc hs
  have hi' := (Rectangle.side_pos (show 0 < d by omega) a).trans_le hi
  have hj' := (Rectangle.side_pos (show 0 < d by omega) b).trans_le hj
  have hk' := (Rectangle.side_pos (show 0 < d by omega) c).trans_le hk
  have hu := Integral.Rank.areas (Int.castRingHom ℚ) hr hi' hj' hk'
  obtain ⟨x,y,z,hxyz⟩ := hr
  let F : Formula i j k r := ⟨x,y,z,hxyz⟩
  exact F.speed ha hb hc hd hi hj hk
    ⟨hi',hj',hk',by omega,by omega,by rw [mul_comm]; omega⟩ hprice

theorem square {ε : ℝ} (hε : 0 < ε) : Speed 1 1 1 (9/4+ε) := by
  apply fast (by norm_num) (by norm_num) (by norm_num)
  norm_num [Rectangle.U, Rectangle.benchmark]
  linarith

theorem thin {ε : ℝ} (hε : 0 < ε) : Speed 1 1 (1/2) (2+ε) := by
  apply fast (by norm_num) (by norm_num) (by norm_num)
  norm_num [Rectangle.U, Rectangle.benchmark]
  linarith

end Rank2.MM
