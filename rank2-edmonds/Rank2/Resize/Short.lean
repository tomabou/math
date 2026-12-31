import Rank2.Resize.Exponential
import Rank2.Resize.Fast

/-!
There is no size-dependent code advice in this result. The smaller
bound applies, in particular, when the reduced dimension is at most
(599/200) log₃ (m+1). The algorithm never tests that inequality.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Resize
open UniformMM RightBasis
variable {C i : ℕ} {B : Config} {D E s ε α : ℝ}

def Short (α : ℝ) (n p m : ℕ) : Prop :=
  (3:ℝ)^(size n p m) ≤ (extent n p m:ℝ)^α ∨
  (3:ℝ)^(size n p m) ≤ (width m:ℝ)^(599/200:ℝ)

def target (α ε : ℝ) (n p m : ℕ) :=
  (extent n p m:ℝ)^(α+ε) + (width m:ℝ)^((599:ℝ)/200+ε)

theorem short_bound (hs : 1 ≤ s) (hε : 0 < ε) (ha : α ≤ 4) (hu : s ≤ α+ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n p m, Short α n p m →
      gridTime s n p m ≤ c * target α ε n p m := by
  obtain ⟨c,hc,h⟩ := search_geometric (show 0 < s by linarith) hε
  refine ⟨2+c,by positivity,fun n p m hd => ?_⟩
  have hN : (1:ℝ) ≤ extent n p m := by
    exact_mod_cast (show 1 ≤ extent n p m by unfold extent;omega)
  have hM : (1:ℝ) ≤ width m := by exact_mod_cast (show 1 ≤ width m by unfold width;omega)
  have hn : 0 ≤ (extent n p m:ℝ)^(α+ε) := by positivity
  have hm : 0 ≤ (width m:ℝ)^((599:ℝ)/200+ε) := by positivity

  have hf : front s n p m ≤ 2 * target α ε n p m :=
    (front_power hs n p m).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hN hu).trans (le_add_of_nonneg_right hm)) (by norm_num))
  rw [add_mul]
  refine add_le_add hf ?_
  rcases hd with hd|hd
  · exact (search_at hc hε hN ha (h _) hd).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm) hc.le)
  · exact (search_at hc hε hM (by norm_num : (599:ℝ)/200 ≤ 4) (h _) hd).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) hc.le)

def General (B : Config) (s α ε : ℝ) : Prop :=
  ∃ A L : ℝ, 0 < A ∧ 0 < L ∧
    Verified (grid B) true (fun n p m => A * gridTime s n p m) ∧
    ∀ n p m, Short α n p m → A * gridTime s n p m ≤ L * target α ε n p m

theorem general (hs : 1 ≤ s) (hε : 0 < ε) (ha : α ≤ 4) (hu : s ≤ α+ε)
    (hg : ∃ A : ℝ, 0 < A ∧ Verified (grid B) true (fun n p m => A * gridTime s n p m)) :
    General B s α ε := by
  obtain ⟨A,hA,h⟩ := hg
  obtain ⟨c,hc,hb⟩ := short_bound hs hε ha hu
  refine ⟨A,A*c,hA,mul_pos hA hc,h,fun n p m hd => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb n p m hd) hA.le


theorem uniform_grid (hε : 0 < ε) (hi : Synth.slack i ≤ ε) :
    General (config i) (9/4+ε) (9/4) ε := by
  obtain ⟨C,D,E,hv⟩ := config_ok i
  exact general (by linarith) hε (by norm_num) le_rfl (hv.grid (by linarith))

theorem explicit_grid (hε : 0 < ε) :
    General UniformExtension.blocks (281/100) (281/100) ε :=
  general (by norm_num) hε (by norm_num) (by linarith) grid_seven

end Rank2.Resize

