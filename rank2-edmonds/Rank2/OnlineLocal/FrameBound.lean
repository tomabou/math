import Rank2.OnlineLocal.Equipment

/-! One family of frames, with a common scalar bound shared by the
two matrix products and by pivoting at every dimension. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.StationRun
open Online Local Local.Square UniformMM Forest Reach
variable {B : Config} {C : ℕ} {s : ℝ}

def Frames (B : Config) (C : ℕ) (s U : ℝ) : Prop :=
  ∀ m p : ℕ, p ≤ dim m → ∃ w : ℕ,
    Safe (frame B m p) w C ∧ (w:ℝ) ≤ U*(Rank2.width m:ℝ)^s

theorem frames (he : 2 < s) (hm : UniformMM.Solves B C 1 1 1 s) :
    ∃ U, 0 < U ∧ Frames B C s U := by
  obtain ⟨D,hD,hs⟩ := UniformElim.of_square he hm
  let U := 13+2*(3*(C:ℝ)+99)+(3*D+99)
  refine ⟨U*(4:ℝ)^s,by unfold U;positivity,?_⟩
  intro m p hp
  have h₀ := size_pos m
  have h₁ := size_line m
  have h₂ : Fintype.card (Line m) ≤ MM.side (dim m) 1 := by simpa [MM.side] using h₁
  have h₃ := (Fintype.card_fin p).trans_le hp
  obtain ⟨u,hu,hw⟩ := Ordinal.product_speed hm h₀ he.le h₁ h₁ h₂ h₁
  obtain ⟨v,hv,ht⟩ := Ordinal.product_speed hm h₀ he.le h₁ h₃ h₂ h₁
  obtain ⟨r,hr,hq⟩ := Ordinal.inverse_speed hs h₀ he.le h₁ h₁
  let w := 13*(dim m*dim m)+u+v+r
  refine ⟨w,⟨⟨by unfold w;omega,hu.weaken (by unfold w;omega) le_rfl,
    Square.wider hr (Nat.le_add_left ..) le_rfl⟩,hp,hv.weaken (by unfold w;omega) le_rfl⟩,?_⟩
  have hr := Elim.square_le h₀ he.le
  unfold w
  push_cast
  rw [mul_assoc U,← Real.mul_rpow (by norm_num) (by positivity)]
  have hd : (4:ℝ)*Rank2.width m = dim m := by unfold dim;push_cast;rfl
  rw [hd]
  unfold U
  linarith

end Rank2.OnlineLocal.StationRun
