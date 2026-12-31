import Rank2.UniformPre.Apply

/-! Three eliminations, seven products, and quadratic array work.
The configuration depends on the exponent, never on the dimensions. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}

theorem runW_bound (n p m w t : ℕ) :
    runW n p m w t ≤ 7*w+3*t+4500*(span n p m*span n p m) := by
  have hN : 0 < span n p m := by unfold span track;omega
  have ht : track m ≤ span n p m := by unfold span track;omega
  have hm : m ≤ span n p m := by unfold span track;omega
  have hd := deliver_bound hN hm
  have hb := table_bound hN ht ht (show 2 ≤ 75 by decide)
  have h₁ := Nat.mul_pos hN hN
  unfold runW computeW blankW compressW stackW columnW rowW
  unfold area at hb ⊢
  omega

theorem price_le (hD : 0 ≤ D) (s : ℝ) (N : ℕ) :
    (price D s N : ℝ) ≤ 12+D*(N:ℝ)^s := by
  unfold price
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact add_le_add le_rfl (Nat.floor_le (by positivity))

theorem scaled (hs : 2 ≤ s) (hD : 0 < D) (C n p m : ℕ) :
    let N := span n p m
    (runW n p m (price C s N) (price D s N):ℝ) ≤
      ((7*C+3*D+5000)*2^s)*(extent n p m:ℝ)^s := by
  let N := span n p m
  have hN : 0 < N := by unfold N span track;omega
  have hv := Elim.square_le hN hs
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₂ : (1:ℝ) ≤ (N:ℝ)*N := by nlinarith
  have he : (N:ℝ)^s ≤ 2^s*(extent n p m:ℝ)^s := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    exact_mod_cast span_le n p m
  apply (Nat.cast_le.mpr (runW_bound ..)).trans
  rw [mul_assoc _ ((2:ℝ)^s)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  push_cast
  have hc := price_le (show 0 ≤ (C:ℝ) by positivity) s N
  have hd := price_le hD.le s N
  change 7*(price C s N:ℝ)+3*(price D s N:ℝ)+4500*((N:ℝ)*N) ≤ _
  linarith only [hv,h₂,hc,hd]

theorem of_square (hs : 2 < s) (hc : UniformMM.Solves B C 1 1 1 s) :
    ∃ D : ℝ, 0 < D ∧ Solves B C D s := by
  obtain ⟨D,hD,he⟩ := UniformElim.of_square hs hc
  refine ⟨(7*C+3*D+5000)*2^s,by positivity,?_⟩
  intro n p m K _ _ g b a ha
  have h : Ready B C D s (span n p m) :=
    ⟨by unfold span track;omega,hc,he⟩
  have ht := h.run_ok ha
  exact ⟨ht.val.1,(Nat.cast_le.mpr ht.work).trans (scaled hs.le hD C n p m),
    ht.peak,ht.val.2⟩

theorem speed {ε : ℝ} (he : 0 < ε) :
    ∃ (B : Config) (C : ℕ) (D : ℝ), 0 < C ∧ 0 < D ∧ Solves B C D (9/4+ε) := by
  obtain ⟨B,C,hC,hp⟩ := UniformMM.square he
  obtain ⟨D,hD,h⟩ := of_square (by linarith) hp
  exact ⟨B,C,D,hC,hD,h⟩

theorem rational {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ∃ (C : ℕ) (D : ℝ), 0 < C ∧ 0 < D ∧
      Solves (squareConfig u v hu hv) C D (9/4+(u:ℝ)/v) := by
  obtain ⟨C,hC,hp⟩ := squareConfig_ok hu hv
  have he : (0:ℝ) < (u:ℝ)/v := by positivity
  obtain ⟨D,hD,h⟩ := of_square (by linarith) hp
  exact ⟨C,D,hC,hD,h⟩

end Rank2.UniformPre
