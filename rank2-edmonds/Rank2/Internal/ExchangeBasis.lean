import Rank2.Internal.ExchangePositive

/-! In a clean chart the tilted frame depends only on the moving center
and the cell being read. This remains true over formal curves. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}
open Pulse (endR endL moved)
open Pencil Transfer Bridge
open Rank2.Prime (Ext inc ind lhs rhs mid upper lower newCells Ray)
open scoped Matrix
variable {a : Left m K} {b : Right m K} {C U : Mid m K} {F G : Frames m K}
    {V : Mid m (Ext K)}

def basis (W : Cells m K) (k : Fin m) (x : K) (i : Fin m) :=
  Matrix.of fun p q : Fin 2 =>
    if q = 0 then endR W k x i p ()
    else (1 : Mat2 K) p 1 / endL W k x i () 1

def shifted (W : Cells m K) (k : Fin m) (x : K) : Cells m K :=
  fun i j => (basis W k x i)⁻¹ * moved W k x i j * basis W k x j

theorem ratio (h : Standard W) :
    Pulse.ratio W k x = 1 := by
  simp [Pulse.ratio,Rank2.Prime.feedback,h.delta,Cut.line]

theorem tilted (hf : Framed a b (Support.all m) F G)
    (hr : Resolves C (scales (spike k x)) U)
    (hw : Standard (cells F C G)) (i : Fin m) :
    G i * Rank2.Prime.tilted F (moveL C U a) (moveR C U b) i =
      basis (cells F C G) k (Pulse.step (cells F C G) k x) i := by
  have he := Pulse.clean_eq hw
  have hw' : Standard (clean (cells F C G)) := by rw [he]; exact hw
  have ha := Pulse.left_displaced hf hr hw' i
  have hb := Pulse.right_displaced hf hr i
  rw [Pulse.resolveR hw' (Pulse.pivot_ok hf hr),ratio hw,one_smul,he] at hb
  rw [he] at ha
  ext p q
  fin_cases q
  · simp only [basis,Rank2.Prime.tilted,Matrix.mul_apply,Matrix.of_apply,←hb]
    rfl
  · have hi : G i * F i = 1 := mul_eq_one_comm.mp (hf.inv i rfl)
    simp only [basis,Rank2.Prime.tilted,Matrix.mul_apply,Matrix.of_apply,ite_eq_right (show (⟨1,by decide⟩:Fin 2) ≠ 0 by decide),
      Rank2.Prime.across,←ha,←mul_div_assoc,← Finset.sum_div]
    rw [←Matrix.mul_apply,hi]

theorem pivot_scalar (hf : Framed a b (Support.all m) F G)
    (hr : Resolves C (scales (spike k x)) U)
    (hw : Standard (cells F C G)) :
    Pulse.pivot F G C k x = Pulse.step (cells F C G) k x • 1 := by
  have hh := Pulse.resolvent (show Standard (clean (cells F C G)) by
    rw [Pulse.clean_eq hw]; exact hw) (Pulse.pivot_ok hf hr)
  have he : Rank2.Prime.feedback (cells F C G) k = 0 := by
    ext i j; simp [Rank2.Prime.feedback,Cut.line,hw.delta,hw.clean]
  rwa [he,Matrix.mul_zero,add_zero] at hh

theorem shifted_cells (hf : Framed a b (Support.all m) F G)
    (hr : Resolves C (scales (spike k x)) U) (hw : Standard (cells F C G))
    {F' G'} (hf' : Framed (moveL C U a) (moveR C U b) (Support.all m) F' G')
    (hu : F' = Rank2.Prime.tilted F (moveL C U a) (moveR C U b)) :
    cells F' (advance C U) G' = shifted (cells F C G) k (Pulse.step (cells F C G) k x) := by
  have hh (i) := tilted hf hr hw i
  rw [←hu] at hh
  funext i j
  have h₁ : G i * F' i * (G' i * F i) = 1 := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (F' i),hf'.inv i rfl,Matrix.mul_one,
      mul_eq_one_comm.mpr (hf.inv i rfl)]
  have h₂ : cells F (advance C U) G i j =
      moved (cells F C G) k (Pulse.step (cells F C G) k x) i j := by
    rw [Pulse.cells_displaced hf hr,pivot_scalar hf hr hw,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,Pulse.moved]
  rw [shifted,←hh,←hh,Matrix.inv_eq_right_inv h₁,← h₂]
  unfold cells
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (F i) (G i),hf.inv i rfl,Matrix.mul_one,
    Matrix.mul_assoc _ (F j) (G j),hf.inv j rfl,Matrix.mul_one]

def motion (W : Cells m K) (k : Fin m) :=
  clean (shifted (Pulse.lift (inc K) W) k (Pulse.step (Pulse.lift (inc K) W) k (ind K)))

theorem sample_motion (hw : Silent W (Support.all m)) (k) : Pulse.Sample W (motion W k) k := by
  obtain ⟨a,C,b,F,G,t,hf,hv,he⟩ := hw.witness
  subst W
  obtain ⟨V,hr⟩ := Rank2.Prime.ray C (pin k)
  have h := Pulse.sampled hr hf hw.standard hv
  have hh := shifted_cells (hf.map (inc K)) (Pulse.sample_ray hr)
    (by rw [Pulse.lift_cells]; exact Pulse.lift_standard _ hw.standard)
    (Pulse.sample_framed hr hf hv) rfl
  rw [Pulse.lift_cells] at hh
  unfold newCells at h
  rw [show mid C V = advance (C.map (inc K)) V from rfl,hh] at h
  exact h

end Rank2.Internal.Exchange
