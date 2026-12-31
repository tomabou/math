import Rank2.UniformElim.Combinations
import Rank2.UniformExtension.Seven

/-! A concrete configuration for direct numerical use. No search is needed
for the integral tensor. The exponent follows by exact integer comparison. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformExtension

theorem seven_price : (7:ℝ) < (2:ℝ)^((281:ℝ)/100) := by
  have h := (Request.price_iff 281 2 7 100 (by decide)).mpr (by decide +kernel)
  simpa only [Nat.cast_ofNat] using h

theorem strassen_mm : ∃ C : ℕ, 0 < C ∧ UniformMM.Solves blocks C 1 1 1 (281/100) := by
  have h : MM.side 2 1 ≤ 2 := by simp [MM.side]
  have hp := fixed_formula (s := 281/100) (formula seven seven_valid)
    (by norm_num) (by norm_num) (by norm_num) le_rfl h h h
    ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
    (by simpa only [Nat.cast_ofNat] using seven_price)
  simpa only [blocks,config,freeze_formula] using hp

theorem strassen : ∃ (C : ℕ) (D : ℝ), 0 < C ∧ 0 < D ∧
    UniformMM.Solves blocks C 1 1 1 (281/100) ∧ Solves blocks C D (281/100) := by
  obtain ⟨C,hC,hp⟩ := strassen_mm
  obtain ⟨D,hD,h⟩ := of_square (by norm_num) hp
  exact ⟨C,D,hC,hD,hp,h⟩

theorem strassen_ordered :
    ∃ (C : ℕ) (D : ℝ), 0 < D ∧ ∀ (n : ℕ), 0 < n → ∀ (h w : ℕ), h ≤ n → w ≤ n →
      let p := labeled blocks n h w
      ∃ t, Ordered p t (4*n) (C*(4*n)) ∧ ((p.work+t:ℕ):ℝ) ≤ D*(n:ℝ)^(281/100:ℝ) := by
  obtain ⟨C,_,hp⟩ := strassen_mm
  exact ⟨C,ordered_of_square (by norm_num) hp⟩

end Rank2.UniformElim
