import Rank2.Internal.PulseEnds

/-! Evolution of the edge weights under a one-site motion. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean first path Silent Locked)
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G : Frames m K} {f : Fin m → Row K}

theorem into (h : Standard W) (e : Edge W i k) :
    endL W k s i * W i k = snk * W i k + (s*(W i k).det) • snk := by
  rw [endL,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,adj h e,Matrix.adjugate_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul]

theorem from_ (h : Standard W) (e : Edge W i k) :
    W k i * endR W k s i = W k i * (src : Col K) + (s*(W i k).det) • src := by
  rw [endR,Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,adj h e,Matrix.adjugate_mul,
    Matrix.smul_mul,Matrix.one_mul,smul_smul]

theorem center (h : Standard W) (e : Edge W i k) :
    value W k s i k = c W k s ^ 2 * H W i k := by
  have hy : (snk : Row K) * (src : Col K) = 0 := by ext; simp [snk,src,Matrix.mul_apply]
  rw [value,toR h,centerR h,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    into h e,Matrix.add_mul,Matrix.smul_mul,hy,smul_zero,add_zero,
    Matrix.smul_apply,Matrix.smul_apply,select,smul_eq_mul,smul_eq_mul,pow_two,mul_assoc]
  rfl

theorem outer (h : Standard W) (e : H W i k = 0) (e' : H W j k = 0) :
    value W k s i j = A W k s i * B W k s j * H W i j := by
  have hy : (snk : Row K) * (src : Col K) = 0 := by ext; simp [snk,src,Matrix.mul_apply]
  rw [value,farL (h.noEdge e),farR e',Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    moved,Matrix.mul_add,Matrix.mul_smul,←Matrix.mul_assoc,to_snk e,Matrix.smul_mul,
    to_snk (h.noEdge e'),Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    hy,smul_zero,smul_zero,smul_zero,add_zero,Matrix.smul_apply,Matrix.smul_apply,select,
    smul_eq_mul,smul_eq_mul,mul_assoc]
  unfold H
  ring

theorem seq (W : Cells m K) (i j k : Fin m) :
    ((snk : Row K) * W i j * W j k * (src : Col K)) () () = H W i j * P W j k + R W i j * H W j k := by
  rw [Matrix.mul_assoc _ (W i j),select]
  simp [Matrix.mul_apply,H,P,R]

theorem border (h : Standard W) (e : Edge W i k) (e' : H W j k = 0) :
    value W k s i j = B W k s j * (A W k s j * H W i j + s * first W k j i) := by
  have hy : (snk : Row K) * (src : Col K) = 0 := by ext; simp [snk,src,Matrix.mul_apply]
  rw [value,farR e',Matrix.mul_smul,moved,Matrix.mul_add,Matrix.mul_smul,
    ←Matrix.mul_assoc _ (W i k),into h e,endL]
  simp only [Matrix.add_mul,Matrix.smul_mul,to_snk (h.noEdge e'),hy,smul_zero,add_zero,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,seq,select]
  rw [←show H W i j = W i j 1 0 from rfl,A,first,h.noEdge e',h.swap i k]
  ring

def linear (W : Cells m K) (i j k : Fin m) :=
  H W i j * (P W i k + P W j k) - H W i k * (P W i j - P W k j) +
  H W j k * (R W i j - R W i k)
def quad (W : Cells m K) (i j k : Fin m) :=
  path W k i j k + H W i k * (W j k).det - H W j k * (W i k).det

theorem inner (h : Standard W) (e : Edge W i k) (e' : Edge W j k) :
    value W k s i j = H W i j + s * linear W i j k + s^2 * quad W i j k := by
  have hy : (snk : Row K) * (src : Col K) = 0 := by ext; simp [snk,src,Matrix.mul_apply]
  have hx : ((snk : Row K) * W k i * W i j * W j k * (src : Col K)) () () = path W k i j k := by
    rw [Matrix.mul_assoc _ (W k i),Matrix.mul_assoc _ (_*_),
      select]; rfl
  rw [value,moved,Matrix.mul_add,Matrix.mul_smul,←Matrix.mul_assoc _ (W i k),
    Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc _ (W k j),into h e,from_ h e',
    endL,endR]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,hy,smul_zero,add_zero,← Matrix.mul_assoc,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,seq,hx,select]
  simp only [←show H W i j = W i j 1 0 from rfl,←show H W i k = W i k 1 0 from rfl,
    ←show H W k j = W k j 1 0 from rfl,linear,quad,h.reverse (h.back e),h.swap i k,h.swap j k]
  ring

end Rank2.Internal.Pulse
