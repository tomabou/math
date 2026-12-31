import Rank2.Prime.FlashForm

/-! The five polynomial conditions and their evaluations in a three-site chart. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Numeric.Flash
open SquareF
variable {K : Type} [Field K] [DecidableEq K] {W : Cells 3 K} {t a b : K}

@[simp] theorem ev_base (i j : Fin 3) (W : Cells 3 K) (a b t : K) :
    ev (base i j) (data W a b) t = W i j := by
  ext p q
  rw [←ev_cell,base,PowerF.at_fixed]
  rfl

@[simp] theorem ev_A (i : Fin 3) (W : Cells 3 K) (a b t : K) :
    (A i).atValue (data W a b) t = Pulse.A W 0 t i := by
  rw [A,PowerF.at_add,PowerF.at_mul,PowerF.at_variable,ev_cell,ev_base,one,PowerF.at_fixed]
  rfl

@[simp] theorem ev_B (i : Fin 3) (W : Cells 3 K) (a b t : K) :
    (B i).atValue (data W a b) t = Pulse.B W 0 t i := by
  rw [B,PowerF.at_add,PowerF.at_mul,PowerF.at_variable,ev_cell,ev_base,one,PowerF.at_fixed]
  rfl

@[simp] theorem ev_mix (i j : Fin 3) (W : Cells 3 K) (a b t : K) :
    ev (mix i j) (data W a b) t = Pulse.moved W 0 t i j := by
  simp only [mix,ev_plus,ev_scale,ev_times,ev_base,PowerF.at_variable,Pulse.moved]

theorem ev_F (hs : Safe W 0 t) (i : Fin 3) (a b : K) :
    ev (F i) (data W a b) t = Pulse.A W 0 t i • axes W 0 t i := by
  have he : one.atValue (data W a b) t = 1 := by rw [one,PowerF.at_fixed]; rfl
  have hz : zero.atValue (data W a b) t = 0 := by rw [zero,PowerF.at_fixed]; rfl
  ext p q
  rw [←ev_cell,F]
  fin_cases p <;> fin_cases q <;>
    simp [PowerF.at_mul,PowerF.at_variable,axes,H,cell,he,hz,hs.a i]

theorem ev_G (hs : Safe W 0 t) (i : Fin 3) (a b : K) :
    ev (G i) (data W a b) t = Pulse.B W 0 t i • coords W 0 t i := by
  have he : one.atValue (data W a b) t = 1 := by rw [one,PowerF.at_fixed]; rfl
  have hz : zero.atValue (data W a b) t = 0 := by rw [zero,PowerF.at_fixed]; rfl
  ext p q
  rw [←ev_cell,G]
  fin_cases p <;> fin_cases q <;>
    simp [PowerF.at_mul,PowerF.at_variable,coords,H,cell,he,hz,hs.b i]

theorem ev_num (hs : Safe W 0 t) (i j : Fin 3) (a b : K) :
    ev (numerator i j) (data W a b) t =
      (Pulse.B W 0 t i * Pulse.A W 0 t j) • raw W 0 t i j := by
  simp only [numerator,ev_times,ev_mix,ev_G hs,ev_F hs,raw,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul]
  rw [mul_comm]

theorem ev_cleared (hs : Safe W 0 t) (a b : K) :
    cleared.atValue (data W a b) t =
      (Pulse.B W 0 t 1 * Pulse.A W 0 t 1 * Pulse.B W 0 t 2 * Pulse.A W 0 t 2) *
        gap (shift W 0 t) 1 2 := by
  simp only [cleared,PowerF.at_sub,PowerF.at_mul,weight,ev_B,ev_A,ev_cell,ev_num hs,
    Matrix.smul_apply,smul_eq_mul,gap,P,R,shift,clean_P,clean_K,delta]
  ring

theorem ev_edge (hs : Safe W 0 t) (a b : K) :
    (numerator 1 2 1 0).atValue (data W a b) t =
      (Pulse.B W 0 t 1 * Pulse.A W 0 t 2) * H (shift W 0 t) 1 2 := by
  simp only [ev_cell,ev_num hs,Matrix.smul_apply,smul_eq_mul,H,shift,clean_H]

theorem ev_target (W : Cells 3 K) (a b t : K) :
    target.atValue (data W a b) t = t*a+t^2*b := by
  rw [target,PowerF.at_mul,PowerF.at_add,PowerF.at_mul,PowerF.at_variable,PowerF.at_fixed,
    PowerF.at_fixed]
  change t * (a+t*b) = _
  ring

end Numeric.Flash

end Rank2.Prime
