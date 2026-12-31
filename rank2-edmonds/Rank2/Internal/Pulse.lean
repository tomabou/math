import Rank2.Internal.CrownSpeed
import Rank2.Internal.NajiCircle

/-! A one-site motion in normalized coordinates. A common terminal
multiplier and a common input feedback are retained. These do not
affect the defect on a nonedge, and only the multiplier affects H. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean)
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k : Fin m}
    {s u x y : K} {F G : Frames m K} {f : Fin m → Row K}

def endL (W : Cells m K) (k : Fin m) (s : K) (i : Fin m) :=
  snk + s • (snk * W k i)
def endR (W : Cells m K) (k : Fin m) (s : K) (i : Fin m) :=
  src + s • (W i k * src)
def moved (W : Cells m K) (k : Fin m) (s : K) (i j : Fin m) :=
  W i j + s • (W i k * W k j)
def value (W : Cells m K) (k : Fin m) (s : K) (i j : Fin m) :=
  (endL W k s i * moved W k s i j * endR W k s j) () ()

structure Chart (W Z : Cells m K) (k : Fin m) (s u : K)
    (F G : Frames m K) (f : Fin m → Row K) : Prop where
  nz : u ≠ 0
  inv : ∀ i, F i * G i = 1
  right : ∀ i, F i * src = u • endR W k s i
  left : ∀ i, snk * G i = endL W k s i
  change : ∀ i j, Z i j = G i * moved W k s i j * F j + src * f j

def Model (W Z : Cells m K) (k : Fin m) (s u : K) := ∃ F G f, Chart W Z k s u F G f

theorem select (M : Mat2 K) : ((snk : Row K) * M * (src : Col K)) () () = M 1 0 := by
  simp [snk,src,Matrix.mul_apply,Fin.sum_univ_two]

theorem hit (h : Model W Z k s u) (i j : Fin m) :
    H Z i j = u * value W k s i j := by
  obtain ⟨F,G,f,h⟩ := h
  have e : (snk : Row K) * (src : Col K) = 0 := by ext; simp [snk,src,Matrix.mul_apply]
  rw [H,←select (Z i j),h.change,Matrix.mul_add,← Matrix.mul_assoc _ src,e,Matrix.zero_mul,add_zero,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,h.left,Matrix.mul_assoc _ (F j),h.right,
    Matrix.mul_smul,Matrix.smul_apply]
  rfl

namespace Chart
variable (h : Chart W Z k s u F G f)
include h

theorem back (i : Fin m) : G i * F i = 1 := mul_eq_one_comm.mp (h.inv i)

theorem start (i : Fin m) : G i * (u • endR W k s i) = src := by
  rw [←h.right,← Matrix.mul_assoc,h.back,Matrix.one_mul]

theorem finish (i : Fin m) : endL W k s i * F i = snk := by
  rw [←h.left,Matrix.mul_assoc,h.back,Matrix.mul_one]

theorem lower (e : endL W k s i * moved W k s i j = x • endL W k s j) :
    Z i j 1 1 = x := by
  have ht : (snk : Row K) * (src : Col K) = 0 := by ext; simp [snk,src,Matrix.mul_apply]
  have t : snk * Z i j = x • snk := by
    rw [h.change,Matrix.mul_add,←Matrix.mul_assoc _ src,ht,Matrix.zero_mul,add_zero,
      ←Matrix.mul_assoc,←Matrix.mul_assoc,h.left,e,Matrix.smul_mul,h.finish]
  simpa [snk,Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun v : Row K => v () 1) t

theorem upper (e : moved W k s i j * endR W k s j = x • endR W k s i) :
    Z i j 0 0 = x + f j () 0 := by
  have t : Z i j * src = x • src + src * f j * src := by
    rw [h.change,Matrix.add_mul,Matrix.mul_assoc _ (F j),h.right,Matrix.mul_smul,
      Matrix.mul_assoc,e,Matrix.mul_smul,smul_comm u,← Matrix.mul_smul,h.start]
  simpa [src,Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun v : Col K => v 0 ()) t

theorem read_gap {z w : K}
    (a : endL W k s i * moved W k s i j = x • endL W k s j)
    (b : moved W k s j i * endR W k s i = y • endR W k s j)
    (c : endL W k s i * moved W k s i i = z • endL W k s i)
    (d : moved W k s i i * endR W k s i = w • endR W k s i) :
    gap (clean Z) i j = x - (y + (z-w)) := by
  simp only [gap,R,P,Rank2.Prime.clean_K,Rank2.Prime.clean_P,delta,h.lower a,h.upper b,
    h.lower c,h.upper d]
  ring

end Chart

theorem scalar (h : Standard W) (i : Fin m) : W i i = P W i i • 1 := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [P,h.loop,h.clean,h.pivot]

theorem adj (h : Standard W) (e : Edge W i j) : W j i = (W i j).adjugate := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [Matrix.adjugate_fin_two,h.rev i j e,h.rev j i (h.back e),h.opp i j e,h.skew i j]

theorem pulse_diag (h : Standard W) (e : Edge W i k) :
    moved W k s i i = (P W i i + s * (W i k).det) • 1 := by
  rw [moved,scalar h,adj h e,Matrix.mul_adjugate,smul_smul,add_smul]

end Rank2.Internal.Pulse

