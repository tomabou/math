import Rank2.UniformResult.Statement
import Rank2.Resize.Exponential

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.UniformResult
open UniformMM (Config)
open Polynomial OnlineExtension
open UniformDense (pass Same Post)
open Synth (Answers)
variable {n p m b C w d : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {B : Config} {A D E s ε : ℝ} {full : Bool} {P Q : ℕ[X]} {u : Engine}
    {a : Data n p m K}
attribute [local irreducible] Pencil.rank

/-- A simpler two-term bound with the original number of variables. -/
noncomputable def cost (ε : ℝ) (full : Bool) (n p m : ℕ) :=
  (extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(Assembly.exponent full ε)

theorem times (hε : 0 < ε) (full : Bool) (n p m : ℕ) :
    Resize.fastTime ε full n p m ≤ 2 * cost ε full n p m := by
  have hs : 1 ≤ (9:ℝ)/4+ε := by linarith
  have he : 0 ≤ Assembly.exponent full ε := by
    unfold Assembly.exponent
    split <;> linarith
  have hm : (width (RightBasis.size n p m):ℝ) ≤ width m := by
    exact_mod_cast Nat.add_le_add_left (RightBasis.size_le n p m) 1
  have h : Resize.power ε full (RightBasis.size n p m) ≤ (width m:ℝ)^(Assembly.exponent full ε) :=
    Real.rpow_le_rpow (by positivity) hm he
  unfold Resize.fastTime cost
  rw [mul_add,two_mul ((width m:ℝ)^(Assembly.exponent full ε))]
  exact add_le_add (Resize.front_power hs ..) (h.trans (le_add_of_nonneg_right (by positivity)))

theorem general (hε : 0 < ε) (ht : OnlineExtension.Target ε) :
    ∃ (B : Config) (u : Engine) (D : ℝ), 0 < D ∧
      ∀ full, Statement (online B u full) full (fun n p m => D * cost ε full n p m) := by
  obtain ⟨B,u,A,hA,h⟩ := main hε ht
  refine ⟨B,u,A*2,by positivity,fun full => ?_⟩
  apply (statement (h full).1 (h full).2).mono
  intro n p m
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (times hε full n p m) hA.le

noncomputable def strict (full : Bool) : ℝ :=
  if full then 3501/1000 else 2996/1000

theorem strict_exponent (full : Bool) :
    Assembly.exponent full (1/1000) = strict full := by
  cases full <;> norm_num [Assembly.exponent,strict]

/-- No balance assumption on the dimensions. The dense-input clause
of Statement also pays for the explicit input arrays. -/
theorem concrete (ht : OnlineExtension.Target (1/1000)) :
    ∃ (B : Config) (u : Engine) (D : ℝ), 0 < D ∧ (2996:ℝ)/1000 < 3 ∧
      ∀ full, Statement (online B u full) full (fun n p m =>
        D * ((extent n p m:ℝ)^(2251/1000:ℝ) + (width m:ℝ)^(strict full))) := by
  obtain ⟨B,u,D,hD,h⟩ := general (by norm_num) ht
  refine ⟨B,u,D,hD,by norm_num,fun full => ?_⟩
  simpa only [cost,strict_exponent,show (9:ℝ)/4+1/1000=2251/1000 by norm_num] using h full


theorem balance {H : ℝ} (hH : 0 < H) (hn : (extent n p m:ℝ) ≤ H * width m) :
    (extent n p m:ℝ)^(2251/1000:ℝ) + (width m:ℝ)^(strict full) ≤
      (H^(2251/1000:ℝ)+1) * (width m:ℝ)^(strict full) := by
  rw [add_mul,one_mul]
  apply add_le_add_left
  have h := Real.rpow_le_rpow (by positivity) hn (by norm_num : (0:ℝ) ≤ 2251/1000)
  rw [Real.mul_rpow hH.le (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Resize.width_power (by cases full <;> norm_num [strict] : (2251:ℝ)/1000 ≤ strict full) _)
    (by positivity))

/-- Strict exponents in the number of variables at bounded aspect,
on the factor input convention. -/
theorem balanced {H : ℝ} (hH : 0 < H) (ht : OnlineExtension.Target (1/1000)) :
    ∃ (B : Config) (u : Engine) (D : ℝ), 0 < D ∧ strict false < 3 ∧
      ∀ (n p m : ℕ) (full : Bool), (extent n p m:ℝ) ≤ H*width m →
      ∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (h : K → ℕ),
        let r := online B u full K h a
        r.val.1 = Pencil.rank a (Support.all m) ∧
        (r.work:ℝ) ≤ D*(width m:ℝ)^(strict full) ∧
        (full = true → Pencil.Solution a r.val.1 r.val.2) := by
  obtain ⟨B,u,D,hD,hq,h⟩ := concrete ht
  refine ⟨B,u,D*(H^(2251/1000:ℝ)+1),by positivity,hq,?_⟩
  intro n p m full hn K _ _ a g
  obtain ⟨_,hs⟩ := h full
  obtain ⟨_,hw,ha,_⟩ := hs n p m
  obtain ⟨hr,hc,hf⟩ := ha K a g
  refine ⟨hr,?_,hf⟩
  rw [mul_assoc]
  exact (Nat.cast_le.mpr hc).trans (hw.trans (mul_le_mul_of_nonneg_left (balance hH hn) hD.le))

end Rank2.UniformResult

