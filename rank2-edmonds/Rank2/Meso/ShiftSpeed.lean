import Rank2.Meso.StripMove

/-! Narrow movement in O(M·S^(5/4+ε)) operations including rank testing, for M=m+1 and S=s+1. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer

namespace Strip

variable {d n p m s h w M N B G c t : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
  {L : Matrix (Fin n) (Line s) K} {E : Matrix (Line m) (Line s) K}
  {R : Matrix (Line s) (Fin p) K} {T : Mid s K} {α : Fin s → K}
  {a : Tools m n p s}

theorem work_bound (hε : 0 < ε) (hw : (w:ℝ) ≤ D*(4*width m)*
    (2*(width s:ℝ))^(5/4+ε)) :
    (totalWork (4*width m) (2*width s) w : ℝ) ≤
    ((205+15*D)*4*(2:ℝ)^(5/4+ε))*(width m:ℝ)*(width s:ℝ)^(5/4+ε) := by
  have hh : (2*(width s:ℝ)) ≤ (2*(width s:ℝ))^(5/4+ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ 2*(width s:ℝ) by unfold width; push_cast; linarith [Nat.cast_nonneg (α := ℝ) s])
      (show (1:ℝ) ≤ 5/4+ε by linarith)
  have hl := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 4*width m)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hl hw
  unfold totalWork
  push_cast
  linarith only [hl,hw]

end Strip
open Strip

theorem shift_speed {ε : ℝ} (hε : 0 < ε) : ShiftSpeed ε := by
  obtain ⟨c,f,D,hD,hh⟩ := Strip.available hε
  obtain ⟨P,hP⟩ := Strip.polynomial c f
  refine ⟨(205+15*D)*4*(2:ℝ)^(5/4+ε),P,by positivity,?_⟩
  intro m n p s hn hp σ
  have hu : s ≤ m := by simpa using Fintype.card_le_of_embedding σ
  obtain ⟨a,w,ha,hw⟩ := hh m n p s (4*width m) (2*width s)
    (by unfold width;omega) (by unfold width;omega)
    (by rw [line_size];unfold width;omega) (by rw [line_size];unfold width;omega)
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  push_cast at hw
  exact ⟨_,_,movement_ok ha σ (fun h => hP h m s hu),work_bound hε hw⟩

end Rank2.Meso
