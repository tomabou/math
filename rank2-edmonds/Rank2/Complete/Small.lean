import Rank2.Uniform

/-! When the retained width is small, the same run recovers the
lexicographically first support in subcubic time. This holds on
both input formats, including the scan of the dense arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rank2
open UniformResult Complete
namespace Complete
open Audit.Dense (Buffers Promise Ordered)

/-- A common bound on full recovery for the two input formats. -/
structure Recovery (f : Program) (n p m : ℕ) (W : ℝ) : Prop where
  factors : ∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (h : K → ℕ),
    let r := f.run true K h a
    r.val.1 = Pencil.rank a (Support.all m) ∧ (r.work:ℝ) ≤ W ∧
      Pencil.Solution a r.val.1 r.val.2
  dense : ∀ (K : Type) [Field K] [DecidableEq K] (a : Buffers n p m K)
    (h : K → ℕ), Promise 2 a →
    let r := Resize.dense (f.run true) h a
    Ordered true a r.val ∧ (r.work:ℝ) ≤ W

private theorem cells (n p m : ℕ) :
    (m+1)*n*p ≤ width (RightBasis.size n p m)*(extent n p m)^2 := by
  rw [Nat.mul_assoc,RightBasis.size,width]
  by_cases hm : m ≤ n*p
  · rw [min_eq_left hm,Nat.add_comm 1,sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by unfold extent;omega) (by unfold extent;omega))
  rw [min_eq_right (le_of_not_ge hm),Nat.mul_comm (m+1)]
  exact Nat.mul_le_mul (by omega)
    ((show m+1 ≤ extent n p m by unfold extent;omega).trans (Nat.le_self_pow (by decide) _))

variable {ε C A : ℝ} {n p m w : ℕ}

/-- The same threshold absorbs both the full search and the dense scan. -/
theorem small_cost (hε : 0 < ε) (hA : 0 < A) (hC : 0 < C)
    (hr : (width (RightBasis.size n p m):ℝ) ≤ C*(extent n p m:ℝ)^(599/700:ℝ))
    (hw : (w:ℝ) ≤ A * Resize.fastTime ε true n p m) :
    ((800*((m+1)*n*p)+400*extent n p m+w:ℕ):ℝ) ≤
      (800*C+400+A*(2+C^(7/2+ε))) * (extent n p m:ℝ)^(599/200+ε) := by
  let N : ℝ := extent n p m
  change _ ≤ C*N^(599/700:ℝ) at hr
  have hN : 1 ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ extent n p m by unfold extent;omega)
  have hp : 0 < N := by linarith
  let U := N^(599/200+ε)
  have hu : N ≤ U := by
    simpa [U] using Real.rpow_le_rpow_of_exponent_le hN
      (by linarith : (1:ℝ) ≤ 599/200+ε)
  have hs : (((m+1)*n*p:ℕ):ℝ) ≤ C * U := by
    have hc : (((m+1)*n*p:ℕ):ℝ) ≤ (width (RightBasis.size n p m):ℝ)*N^2 := by
      unfold N
      exact_mod_cast (cells n p m)
    refine hc.trans ((mul_le_mul_of_nonneg_right hr (sq_nonneg _)).trans ?_)
    rw [mul_assoc,← Real.rpow_two,← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) hC.le
  have ht : Resize.fastTime ε true n p m ≤ (2+C^(7/2+ε))*U := by
    rw [Resize.fastTime,add_mul]
    refine add_le_add ((Resize.front_power (by linarith) n p m).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
        (by norm_num))) ?_
    refine (Real.rpow_le_rpow (by positivity) hr (by linarith : (0:ℝ) ≤ 7/2+ε)).trans ?_
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hp.le _),← Real.rpow_mul hp.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
      (by positivity)
  rw [add_mul (800*C+400),add_mul (800*C),mul_assoc (800:ℝ),mul_assoc A]
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul 800,Nat.cast_mul 400,Nat.cast_ofNat,Nat.cast_ofNat]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
    (mul_le_mul_of_nonneg_left hu (by norm_num))) (hw.trans (mul_le_mul_of_nonneg_left ht hA.le))

end Complete

/-- No aspect-ratio assumption. The size condition is only used
for the analysis, and the fixed program works for every C. -/
theorem uniform_small {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Complete.Program, f.Checked ε ∧ Stable (f.run true) ∧ Complete.Binary (f.run true) ∧
      ∀ C : ℝ, 0 < C → ∃ D : ℝ, 0 < D ∧ ∀ n p m : ℕ,
        (width (RightBasis.size n p m):ℝ) ≤ C*(extent n p m:ℝ)^(599/700:ℝ) →
        Recovery f n p m (D*(extent n p m:ℝ)^(599/200+ε)) := by
  obtain ⟨f,A,hA,hf,h⟩ := uniform_compressed hε
  obtain ⟨hs,hv⟩ := h true
  refine ⟨f,hf,hs,binary (full:=true) hε (show 0 < A*2 by positivity) (hv.mono ?_),
    fun C hC => ⟨800*C+400+A*(2+C^(7/2+ε)),by positivity,?_⟩⟩
  · intro n p m
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (times hε true n p m) hA.le
  intro n p m hr
  obtain ⟨_,h₀⟩ := hv
  obtain ⟨w,hw,ha,hd,_⟩ := h₀ n p m
  have ht := small_cost hε hA hC hr hw
  constructor
  · intro K _ _ a g
    obtain ⟨eq,le,hx⟩ := ha K a g
    exact ⟨eq,(Nat.cast_le.mpr (le.trans (Nat.le_add_left ..))).trans ht,hx rfl⟩
  · intro K _ _ a g hp
    obtain ⟨eq,le,_⟩ := hd K a g hp
    exact ⟨eq,(Nat.cast_le.mpr le).trans ht⟩

theorem uniform_small_strict :
    ∃ f : Complete.Program, f.Checked (1/1000) ∧ Stable (f.run true) ∧
      Complete.Binary (f.run true) ∧ (2996:ℝ)/1000 < 3 ∧
      ∀ C : ℝ, 0 < C → ∃ D : ℝ, 0 < D ∧ ∀ n p m : ℕ,
        (width (RightBasis.size n p m):ℝ) ≤ C*(extent n p m:ℝ)^(599/700:ℝ) →
        Recovery f n p m (D*(extent n p m:ℝ)^(2996/1000:ℝ)) := by
  obtain ⟨f,hf,hs,hb,h⟩ := uniform_small (by norm_num : (0:ℝ) < 1/1000)
  rw [show (599:ℝ)/200+1/1000=2996/1000 by norm_num] at h
  exact ⟨f,hf,hs,hb,by norm_num,h⟩

end Rank2
