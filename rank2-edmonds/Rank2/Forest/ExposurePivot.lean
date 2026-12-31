import Rank2.Forest.ExposureReveal
import Rank2.Internal.ExchangeRaw

/-! Four scalar equations for the two directions of a split pivot.
The reverse follows by taking adjugates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)


theorem fitted_clean :
    FitsCells (clean W) x r u t ↔ FitsCells W x r u t := by
  rw [fits_cells,fits_cells]
  simp only [clean,Exchange.strip,sub_left_inj]

theorem gap_clean (W : Cells m K) (i j) :
    gap (clean W) i j = defect W i j := by simp [gap,P,R,defect]

theorem edge_clean (W : Cells m K) (i j) : Edge (clean W) i j ↔ Edge W i j := by
  simp [Edge,H]

theorem form_adj (A B C : Mat2 K) :
    (form A B C).adjugate = form C.adjugate B.adjugate A.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two,form] <;> ring_nf <;> simp

theorem fitted_of_adj (hw : Standard W) (ex : Edge W x r) (eu : Edge W u r)
    (hu : W t u = (W u t).adjugate) (hx : W t x = (W x t).adjugate)
    (hf : W u t = form (W u r) (W x r) (W x t)) :
    FitsCells W x r u t := by
  refine fits_cells.mpr ⟨hf,?_⟩
  rw [hu,hf,hx,Pulse.adj hw eu,Pulse.adj hw ex,form_adj]

theorem fitted (hw : Standard W) (ex : Edge W x r) (eu : Edge W u r)
    (hu : W t u = (W u t).adjugate) (hx : W t x = (W x t).adjugate)
    (hh : H W u t * H W x r = H W u r * H W x t)
    (hp : (P W u t - P W x t) * H W x r = (P W u r - P W x r) * H W x t)
    (hr : (R W u t - R W u r) * H W x r = H W u r * (R W x t - R W x r))
    (hq : (Q W u t-Q W x t-Q W u r+Q W x r) * H W x r =
      (P W u r - P W x r) * (R W x t - R W x r)) :
    FitsCells W x r u t := by
  refine fitted_of_adj hw ex eu hu hx ?_
  unfold Edge at ex
  simp only [P,Q,R,H] at ex hp hq hh hr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [form] <;> field_simp
  · linear_combination hp
  · linear_combination hq
  · exact hh
  · linear_combination hr

structure Wedge (W : Cells m K) (u x r : Fin m) : Prop where
  a : Edge W u r
  b : Edge W x r
  linear : first W u x r = 0
  firstQ : third W u x r = 0
  reverseQ : third W x u r = 0

theorem wedge (h : Silent W s) (hu : s u = true) (hx : s x = true)
    (hr : s r = true) (hd : Locked W u x)
    (eu : Edge W u r) (ex : Edge W x r) : Wedge W u x r :=
  ⟨eu,ex,h.first_zero hu hx hr hd,
    h.third_zero hu hx hr hd eu (h.standard.back ex),
    h.third_zero hx hu hr hd.symm ex (h.standard.back eu)⟩

end Rank2.Expose

