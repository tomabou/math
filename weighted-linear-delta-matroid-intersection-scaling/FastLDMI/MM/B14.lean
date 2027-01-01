import FastLDMI.MM.GridFast
import FastLDMI.MM.ElimExponent
import FastLDMI.MM.CompressedCount

/-! Both estimates of B14 for a principal pivot. Cost is for one
execution, with the compaction of the mask included. -/

namespace FastLDMI.MM.Schur
noncomputable section

variable {s : Seed} {d : Bank} {B C ε : ℝ} {F : Type} [Field F] [DecidableEq F]
variable {m k : ℕ}

private theorem principal_power (hε : 0 < ε) (hk : k ≤ m) :
    ((k+1 : ℕ):ℝ)^(9/4+ε) ≤ (2:ℝ)^(9/4+ε) * Bank.roof (m+1) k ε := by
  have ht : 0 ≤ 9/4+ε := by linarith
  by_cases h : k = 0
  · subst k
    have hu : 1 ≤ (2:ℝ)^(9/4+ε) := Real.one_le_rpow (by norm_num) ht
    have hr := Bank.roof_one (k := 0) (Nat.succ_pos m) hε.le
    simpa using one_le_mul_of_one_le_of_one_le hu hr
  have kp : 0 < k := Nat.pos_of_ne_zero h
  have e : ((k+1:ℕ):ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show k+1 ≤ 2*k from by omega)
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) e ht).trans
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (le_max_right _ _)
  rw [show 9/4+ε = 7/4+ε+(1/2:ℝ) by ring, Real.rpow_add (by positivity : 0 < (k:ℝ))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hk.trans (Nat.le_succ _)))
    (by linarith)

def factor (B C ε : ℝ) := 500 + B*(2:ℝ)^(9/4+ε) + C + C

theorem compact_bound (hε : 0 < ε) (gs : Performance s (9/4+ε) B)
    (gd : Bank.Performance d ε C) (F : Type) [Field F] (hk : k ≤ m) :
    (compactBudget s d F m k : ℝ) ≤ factor B C ε * Bank.roof (m+1) k ε := by
  have pos := Nat.succ_pos m
  have top := Nat.le_succ m
  have small := hk.trans top
  have cost := gs.bound F k k
  rw [max_self] at cost
  have q : ((m+1 : ℕ):ℝ)^2 ≤ Bank.roof (m+1) k ε := by
    have hp : (1:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m+1 from pos)
    apply le_trans _ (le_max_left _ _)
    simpa using Real.rpow_le_rpow_of_exponent_le hp (show (2:ℝ) ≤ 2+ε by linarith)
  unfold compactBudget factor
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
    add_mul,add_mul,add_mul,mul_assoc B]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left q (by norm_num))
    (cost.trans (mul_le_mul_of_nonneg_left (principal_power hε hk) gs.pos.le)))
    (gd.bound F pos small top small)) (gd.bound F pos top top small)

def first (N k : ℕ) (ε : ℝ) : ℝ := (N:ℝ)^(2+ε) + (N:ℝ)^(3/2+ε)*k
def second (N k : ℕ) (ε : ℝ) : ℝ :=
  (N:ℝ)^(2+ε) + (N:ℝ)^(7/4+ε)*Real.sqrt k

theorem compact_both (hε : 0 < ε) (gs : Performance s (9/4+ε) B)
    (gd : Bank.Performance d ε C) (F : Type) [Field F] (hk : k ≤ m) :
    (compactBudget s d F m k : ℝ) ≤
      factor B C ε * min (first (m+1) k ε) (second (m+1) k ε) := by
  have hb := gs.pos
  have hc := gd.pos
  apply (compact_bound hε gs gd F hk).trans
  exact mul_le_mul_of_nonneg_left
    (le_min (Bank.roof_first (Nat.succ_pos m) k ε) (Bank.roof_second (Nat.succ_pos m) k ε))
    (by unfold factor; positivity)

/-- The two multiplication programs are chosen once, independently of
the field, input dimension and selected set. Failure is equivalent to
singularity. On success the matrix realizes the entire coordinate swap
and its principal restriction is the inverse of the selected block. -/
theorem principal_b14 (hε : 0 < ε) :
    ∃ (s : Seed) (d : Bank) (D : ℝ), 0 < D ∧ ∀ (F : Type) [Field F] [DecidableEq F] (m : ℕ),
      Scaling.Task.Deterministic (compressedTask (F := F) (m := m) s d) ∧
      ∀ (A : Sq F m) (b : Flags m), ∃ z t,
        compressedTask s d (A,b) z t ∧ PivotResult A b z ∧
        (t:ℝ) ≤ D * min (first (m+1) (mask b).card ε) (second (m+1) (mask b).card ε) := by
  obtain ⟨s,_,prod⟩ := square hε
  obtain ⟨B,gs⟩ := performance prod (by linarith)
  obtain ⟨d,C,gd⟩ := Bank.exists_bank hε
  have hb := gs.pos
  have hc := gd.pos
  refine ⟨s,d,factor B C ε,by unfold factor; positivity,?_⟩
  intro F inst dec m
  refine ⟨compressed_deterministic _ _,?_⟩
  intro A b
  obtain ⟨z,t,run,post,cost⟩ := compressed_total gs.good gd.good A b
  have hk := (compact_chosen b).le
  rw [(compact_chosen b).card] at hk
  exact ⟨z,t,run,post,(Nat.cast_le.mpr cost).trans (compact_both hε gs gd F hk)⟩

end
end FastLDMI.MM.Schur
