import Rank2.Internal.PulseGap

/-! Resolvent calculus in the old frame. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}

def step (W : Cells m K) (k : Fin m) (x : K) := x / (1-x*R W k k)
def ratio (W : Cells m K) (k : Fin m) (x : K) := (1-step W k x * feedback W k () 0)⁻¹

theorem conjugate (hr : Resolves M (Site.probe x) T) (he : D * E = 1) :
    Resolves (E * M * D) (Site.probe x) (E * T * D) := by
  have h' := mul_eq_one_comm.mp he
  have hp (M : Mat2 K) : Site.probe x * M = x • M := by
    rw [Site.probe,Matrix.smul_mul,Matrix.one_mul]
  have hp' (M : Mat2 K) : M * Site.probe x = x • M := by
    rw [Site.probe,Matrix.mul_smul,Matrix.mul_one]
  have hi : E * Site.probe x * D = Site.probe x := by
    rw [hp', Matrix.smul_mul,h']; rfl
  constructor
  · have hh := congrArg (fun X => E * X * D) hr.left
    simp only [Matrix.mul_add,Matrix.add_mul,hi,hp,Matrix.smul_mul,Matrix.mul_smul] at hh ⊢
    rw [Matrix.mul_assoc _ D (E * T * D),←Matrix.mul_assoc D,←Matrix.mul_assoc D,he,
      Matrix.one_mul]
    simpa only [←Matrix.mul_assoc] using hh
  · have hh := congrArg (fun X => E * X * D) hr.right
    simp only [Matrix.mul_add,Matrix.add_mul,hp',Matrix.smul_mul,Matrix.mul_smul] at hh ⊢
    rw [Matrix.mul_assoc _ D (E * M * D),←Matrix.mul_assoc D,←Matrix.mul_assoc D,he,
      Matrix.one_mul]
    simpa only [←Matrix.mul_assoc,h',Site.probe] using hh

theorem unlock (hw : Standard (clean W)) (hr : Resolves (W k k) (Site.probe x) T) :
    1-x*R W k k ≠ 0 ∧ 1-x*P W k k ≠ 0 := by
  have he := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hr.regular)
  have hz : H W k k = 0 := by simpa [H] using hw.loop k
  simp [Site.probe,Matrix.det_fin_two,show W k k 1 0 = 0 from hz] at he
  exact ⟨he.2,he.1⟩

theorem open_ratio (hw : Standard (clean W)) (hr : Resolves (W k k) (Site.probe x) T) :
    ratio W k x ≠ 0 := by
  obtain ⟨he,he'⟩ := unlock hw hr
  unfold ratio step
  apply inv_ne_zero
  intro h
  apply he'
  field_simp at h
  simp only [P,R,Rank2.Prime.feedback,delta,line,Matrix.of_apply,ite_true] at *
  linear_combination h

theorem resolvent (hw : Standard (clean W)) (hr : Resolves (W k k) (Site.probe x) T) :
    T = step W k x • (1 + T * src * feedback W k) := by
  have hr' := hr.right
  have h : W k k = R W k k • 1 + src * feedback W k := by
    rw [← show P (clean W) k k = R W k k by simp [hw.same,R],
      ← scalar hw,clean,sub_add_cancel]
  rw [h, Site.probe, Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    Matrix.mul_smul,Matrix.mul_one,←Matrix.mul_assoc] at hr'
  rw [step,div_eq_mul_inv,mul_comm,mul_smul]
  apply (eq_inv_smul_iff₀ (unlock hw hr).1).mpr
  rw [sub_smul,one_smul,mul_smul,sub_eq_iff_eq_add]
  refine hr'.symm.trans ?_
  module


theorem resolveL (hw : Standard (clean W)) (hr : Resolves (W k k) (Site.probe x) T) :
    snk * T = step W k x • snk := by
  have hh := congrArg (fun X => (snk : Row K) * X) hr.left
  have hh' : (snk : Row K) * W k k = R W k k • snk :=
    to_snk (by simpa [H] using hw.loop k)
  rw [Site.probe,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,←Matrix.mul_assoc,hh',Matrix.smul_mul] at hh
  rw [step,div_eq_mul_inv,mul_comm,mul_smul]
  apply (eq_inv_smul_iff₀ (unlock hw hr).1).mpr
  rw [sub_smul,one_smul,mul_smul,sub_eq_iff_eq_add]
  exact hh.symm

def right (W : Cells m K) (k : Fin m) (T : Mat2 K) (i : Fin m) :=
  src + W i k * T * src

theorem factor (hw : Standard (clean W)) (hr : Resolves (W k k) (Site.probe x) T) (i) :
    W i k * T = step W k x • (clean W i k + right W k T i * feedback W k) := by
  calc
    _ = W i k * (step W k x • (1 + T * src * feedback W k)) :=
      congrArg (W i k * ·) (resolvent hw hr)
    _ = _ := by
      rw [Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,right,Matrix.add_mul,clean,
        ←Matrix.mul_assoc,←Matrix.mul_assoc]
      abel_nf

theorem resolveR (hw : Standard (clean W)) (hr : Resolves (W k k) (Site.probe x) T) (i) :
    right W k T i = ratio W k x • endR (clean W) k (step W k x) i := by
  have hu : 1-step W k x * feedback W k () 0 ≠ 0 := by
    intro he; exact open_ratio hw hr (by simp [ratio,he])
  have hb (A : Col K) : A * Rank2.Prime.feedback W k * (src : Col K) =
      Rank2.Prime.feedback W k () 0 • A := by
    ext; simp [src,Matrix.mul_apply,mul_comm]
  rw [ratio]
  apply (eq_inv_smul_iff₀ hu).mpr
  rw [sub_smul,one_smul,mul_smul,sub_eq_iff_eq_add]
  calc
    _ = src + step W k x • (clean W i k + right W k T i * feedback W k) * src := by
      rw [←factor hw hr]; rfl
    _ = _ := by rw [Matrix.smul_mul,Matrix.add_mul,hb,endR,smul_add,add_assoc]


def feed (W : Cells m K) (k : Fin m) (x : K) (j) :=
  feedback W j + step W k x • (feedback W k * clean W k j)

theorem cell (hw : Standard (clean W)) (hr : Resolves (W k k) (Site.probe x) T) (i j) :
    W i j + W i k * T * W k j =
      moved (clean W) k (step W k x) i j + right W k T i * feed W k x j := by
  have hh : W i k * T * clean W k j =
      step W k x • (clean W i k * clean W k j) +
      right W k T i * (step W k x • (Rank2.Prime.feedback W k * clean W k j)) := by
    rw [factor hw hr,Matrix.smul_mul,Matrix.add_mul,Matrix.mul_assoc (right W _ _ _),
      smul_add,Matrix.mul_smul]
  have hp : W i k * T * W k j = W i k * T * clean W k j +
      W i k * T * src * feedback W j := by
    rw [clean,Matrix.mul_sub,Matrix.mul_assoc _ src,sub_add_cancel]
  have hq : W i j = clean W i j + src * feedback W j := (sub_add_cancel ..).symm
  rw [hp,hh,hq,moved,feed,Matrix.mul_add (right W k T i),
    show right W k T i * feedback W j = src * feedback W j +
      W i k * T * src * feedback W j from Matrix.add_mul ..]
  abel

end Rank2.Internal.Pulse
