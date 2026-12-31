import Rank2.UniformElim.Report
import Rank2.UniformMM.Effective

/-! Uniform rank, selected inverse and index masks, with no program
or table selected separately for individual input sizes. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM

theorem speed {ε : ℝ} (he : 0 < ε) :
    ∃ (B : Config) (C : ℕ) (D : ℝ), 0 < C ∧ 0 < D ∧ Solves B C D (9/4+ε) := by
  obtain ⟨B,C,hC,hp⟩ := UniformMM.square he
  obtain ⟨D,hD,h⟩ := of_square (by linarith) hp
  exact ⟨B,C,D,hC,hD,h⟩

/-- An executable choice of the matrix multiplication data from ε = u/v. -/
theorem rational {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ∃ (C : ℕ) (D : ℝ), 0 < C ∧ 0 < D ∧
      Solves (squareConfig u v hu hv) C D (9/4+(u:ℝ)/v) := by
  obtain ⟨C,hC,hp⟩ := squareConfig_ok hu hv
  have he : (0:ℝ) < (u:ℝ)/v := by positivity
  obtain ⟨D,hD,h⟩ := of_square (by linarith) hp
  exact ⟨C,D,hC,hD,h⟩

end Rank2.UniformElim
