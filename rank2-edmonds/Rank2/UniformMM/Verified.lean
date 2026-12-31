import Rank2.UniformMM.Speed
import Rank2.Integral

/-! The numerical matrix-exponent input is used only once to select fixed
integer tables. Every subsequent size uses the same executable generator. -/
set_option autoImplicit false
namespace Rank2.UniformMM
open OAI.LinearAlgebra.MatrixExponent

theorem fast {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : Rectangle.U a b c < s) : Speed a b c s := by
  obtain ⟨d,i,j,k,r,hd,hi,hj,hk,hr,hprice⟩ := Integral.witness ha hb hc hs
  have hi' := (Rectangle.side_pos (show 0 < d by omega) a).trans_le hi
  have hj' := (Rectangle.side_pos (show 0 < d by omega) b).trans_le hj
  have hk' := (Rectangle.side_pos (show 0 < d by omega) c).trans_le hk
  have hu := Integral.Rank.areas (Int.castRingHom ℚ) hr hi' hj' hk'
  obtain ⟨x,y,z,hxyz⟩ := hr
  let F : MM.Formula i j k r := ⟨x,y,z,hxyz⟩
  exact from_formula F ha hb hc hd hi hj hk
    ⟨hi',hj',hk',by omega,by omega,by rw [mul_comm]; omega⟩ hprice

theorem square {ε : ℝ} (hε : 0 < ε) : Speed 1 1 1 (9/4+ε) := by
  apply fast (by norm_num) (by norm_num) (by norm_num)
  norm_num [Rectangle.U, Rectangle.benchmark]
  linarith

/-- h × q by q × w with q ≤ ⌈√n⌉ and h,w ≤ n. -/
theorem thin {ε : ℝ} (hε : 0 < ε) : Speed 1 1 (1/2) (2+ε) := by
  apply fast (by norm_num) (by norm_num) (by norm_num)
  norm_num [Rectangle.U, Rectangle.benchmark]
  linarith

end Rank2.UniformMM
