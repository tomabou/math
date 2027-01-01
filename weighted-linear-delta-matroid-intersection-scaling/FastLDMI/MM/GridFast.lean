import FastLDMI.MM.Grid
import FastLDMI.MM.Fast

/-! Choose all seeds and the single uniform constant before the field,
the dimensions and the matrix entries are known. -/

namespace FastLDMI.MM.Bank
open OAI.LinearAlgebra.MatrixExponent

noncomputable section
variable {r : ℕ} {ε C : ℝ}

theorem U_le {z : ℝ} (hz : 1/2 ≤ z) (hz' : z ≤ 1) :
    Rectangle.U 1 1 z ≤ 7/4 + z/2 := by
  unfold Rectangle.U
  rw [if_pos (le_min hz' hz')]
  unfold Rectangle.benchmark
  rw [max_eq_left (by linarith)]
  have hp : 0 < 4*1*1*z := by linarith
  rw [← le_sub_iff_add_le', div_le_iff₀ hp]
  nlinarith [mul_nonneg (show 0 ≤ 2*z-1 by linarith) (sub_nonneg.mpr hz')]

structure Performance (b : Bank) (ε C : ℝ) : Prop where
  pos : 0 < C
  good : b.Good
  bound : ∀ (F : Type) [Field F] {N m n k : ℕ}, 0 < N → m ≤ N → n ≤ N → k ≤ N →
    (b.time F N m n k : ℝ) ≤ C * roof N k ε

private theorem assemble (hε : 0 < ε) (hr : 0 < r)
    (gap : 1 ≤ ((2*r:ℕ):ℝ) * ε)
    (seeds : Fin (r+1) → Seed) (fee : Fin (r+1) → ℝ)
    (spec : ∀ j, Certified (seeds j) 1 1 (grade r j.val)
      (Rectangle.U 1 1 (grade r j.val) + ε/2) (fee j)) :
    ∃ C, Performance ⟨r,hr,seeds⟩ ε C := by
  let totalFee := ∑ j, fee j
  let dispatch := ((20 + 27*r : ℕ) : ℝ)
  have nonneg : ∀ j, 0 ≤ fee j := fun j => (spec j).pos.le
  have cap (j) : fee j ≤ totalFee :=
    Finset.single_le_sum (f := fee) (fun i _ => nonneg i) (Finset.mem_univ j)
  have pos : 0 < totalFee := (spec 0).pos.trans_le (cap 0)
  have base : 0 < dispatch := by unfold dispatch; positivity
  refine ⟨dispatch + totalFee, add_pos base pos, ?_, ?_⟩
  · intro F inst N m n k hN hm hn hk X Y
    have hL : N ≤ ⌈(N:ℝ)^(1:ℝ)⌉₊ := by simp
    have e := ((spec (choose r N k).value).valid hN (hm.trans hL) (hn.trans hL)
      (selected_grade hr hk).1 X Y).1
    change Matrix.of ((seeds (choose r N k).value).run N X Y).value = _
    rw [e]
    ext i j
    rw [Matrix.mul_apply]
    rfl
  · intro F inst N m n k hN hm hn hk
    let j := (choose r N k).value
    have hL : N ≤ ⌈(N:ℝ)^(1:ℝ)⌉₊ := by simp
    have e := ((spec j).valid hN (hm.trans hL) (hn.trans hL)
      (selected_grade hr hk).1 (fun _ _ => (0:F)) (fun _ _ => (0:F))).2
    rw [Seed.run_eq] at e
    obtain ⟨lo,hi⟩ := grade_range hr (show j.val ≤ r from Nat.le_of_lt_succ j.isLt)
    have hpow := grade_cost hN hk hε hr gap (U_le lo hi)
    have hroof := roof_one (k := k) hN hε.le
    have setup : (((choose r N k).cost + 3 : ℕ) : ℝ) ≤ dispatch := by
      unfold dispatch
      exact_mod_cast (show (choose r N k).cost + 3 ≤ 20 + 27*r from by
        have := choose_cost r N k; omega)
    change (((choose r N k).cost + 3 + (seeds j).work F N m n k : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add,add_mul]
    apply add_le_add
    · exact setup.trans (le_mul_of_one_le_right base.le hroof)
    · exact e.trans (mul_le_mul (cap j) hpow (by positivity) pos.le)

theorem exists_bank (hε : 0 < ε) : ∃ (b : Bank) (C : ℝ), Performance b ε C := by
  classical
  obtain ⟨r,hr,gap⟩ := grid_exists hε
  have h (j : Fin (r+1)) :
      ∃ (s : Seed) (c : ℝ), Certified s 1 1 (grade r j.val)
        (Rectangle.U 1 1 (grade r j.val) + ε/2) c := by
    have lo := (grade_range hr (Nat.le_of_lt_succ j.isLt)).1
    exact rectangular (by norm_num) (by norm_num) (by linarith) (half_pos hε)
  choose seeds fee spec using h
  exact ⟨⟨r,hr,seeds⟩,assemble hε hr gap seeds fee spec⟩

end
end FastLDMI.MM.Bank
