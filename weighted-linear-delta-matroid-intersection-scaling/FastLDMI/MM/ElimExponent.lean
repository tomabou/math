import FastLDMI.MM.Tasks
import FastLDMI.MM.Exponent

/-!
If matrix multiplication is certified at exponent `t > 2`, the full
programs for rank profiles, generalized inverse, and principal pivot are
certified at exactly the same exponent. In particular the exponent gap is
only used once, in selecting the multiplication seed.
-/

namespace FastLDMI.MM

open Schur

variable {s : Seed} {t C : ℝ} {F : Type} [Field F]

theorem Certified.good (g : Certified s 1 1 1 t C) : Good s := by
  intro F inst L m n k hl hm hn hk A B
  have hL : L ≤ ⌈(L : ℝ)^(1 : ℝ)⌉₊ := by simp
  have e := (g.valid hl (hm.trans hL) (hn.trans hL) (hk.trans hL) A B).1
  rw [e]
  ext i j
  rw [Matrix.mul_apply]
  rfl

theorem Certified.work_bound (g : Certified s 1 1 1 t C) (F : Type) [Field F]
    {L m n k : ℕ} (hl : 0 < L) (hm : m ≤ L) (hn : n ≤ L) (hk : k ≤ L) :
    (s.work F L m n k : ℝ) ≤ C * (L : ℝ)^t := by
  have hL : L ≤ ⌈(L : ℝ)^(1 : ℝ)⌉₊ := by simp
  have e := (g.valid hl (hm.trans hL) (hn.trans hL) (hk.trans hL)
    (fun _ _ => (0:F)) (fun _ _ => (0:F))).2
  rw [Seed.run_eq] at e
  exact e

namespace Schur

private theorem dominated (ht : 2 < t) (h : ℕ) :
    (width h : ℝ)^2 ≤ (width h : ℝ)^t := by
  have hp : (1 : ℝ) ≤ width h := by exact_mod_cast (show 1 ≤ width h from width_pos h)
  simpa using Real.rpow_le_rpow_of_exponent_le hp ht.le

private theorem width_scale (h : ℕ) (t : ℝ) :
    (width (h+1) : ℝ)^t = (2 : ℝ)^t * (width h : ℝ)^t := by
  rw [width, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]

theorem rec_geometric (g : Certified s 1 1 1 t C) (ht : 2 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ (F : Type) [Field F] (h : ℕ),
      ((recCost s F h + 27*h : ℕ) : ℝ) ≤ B * (width h : ℝ)^t := by
  let u := (2:ℝ)^t
  let D := 24*C + 2000
  let B := max (49:ℝ) (D*u / (u - 4))
  have hu : 4 < u := by
    have e := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) ht
    norm_num [u] at e ⊢
    exact e
  have hB : 49 ≤ B := le_max_left _ _
  have step : 4*B + D*u ≤ B*u := by
    have d : D*u ≤ B*(u-4) :=
      (div_le_iff₀ (sub_pos.mpr hu)).mp (le_max_right _ _)
    linarith only [d]
  refine ⟨B, by linarith only [hB], ?_⟩
  intro F inst h
  induction h with
  | zero => simpa [recCost,width] using hB
  | succ h ih =>
    let L := width (h+1)
    have hmul : (squareTime s F L : ℝ) ≤ C*(L : ℝ)^t :=
      g.work_bound F (width_pos _) le_rfl le_rfl le_rfl
    have hquad := dominated ht (h+1)
    calc
      _ ≤ 4 * ((recCost s F h + 27*h : ℕ) : ℝ) +
          24*(squareTime s F L : ℝ) + 2000*(L:ℝ)^2 := by
        exact_mod_cast recCost_succ s F h
      _ ≤ 4*(B * (width h : ℝ)^t) + 24*(C*(L:ℝ)^t) + 2000*(L:ℝ)^t :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num))
          (mul_le_mul_of_nonneg_left hmul (by norm_num)))
          (mul_le_mul_of_nonneg_left hquad (by norm_num))
      _ = (4*B + D*u) * (width h : ℝ)^t := by
        unfold L D u
        rw [width_scale]
        ring
      _ ≤ B*u * (width h : ℝ)^t :=
        mul_le_mul_of_nonneg_right step (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = _ := by rw [width_scale, mul_assoc]

structure Performance (s : Seed) (t B : ℝ) : Prop where
  good : Good s
  pos : 0 < B
  bound : ∀ (F : Type) [Field F] (m n : ℕ),
    (budget s F m n (depth m n) : ℝ) ≤ B * ((max m n + 1 : ℕ) : ℝ)^t

theorem performance (g : Certified s 1 1 1 t C) (ht : 2 < t) :
    ∃ B : ℝ, Performance s t B := by
  obtain ⟨D,hD,recBound⟩ := rec_geometric g ht
  let E := D + C + C + 1000
  have hc := g.pos
  have hE : 0 < E := by unfold E; positivity
  refine ⟨E * (2 : ℝ)^t, g.good, by positivity, ?_⟩
  intro F inst m n
  let h := depth m n
  let N := max m n + 1
  let L := width h
  obtain ⟨hm,hn,hcap⟩ := fits m n
  have hlo : 0 < L := width_pos h
  have hw : (L : ℝ)^t ≤ (2 : ℝ)^t * (N : ℝ)^t := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by linarith)
    exact_mod_cast hcap
  calc
    _ = ((recCost s F h + 27*h : ℕ) : ℝ) +
        (s.work F L m m n : ℝ) + (s.work F L n n m : ℝ) + 1000*(L : ℝ)^2 := by
      unfold budget
      push_cast
      rfl
    _ ≤ D*(L:ℝ)^t + C*(L:ℝ)^t + C*(L:ℝ)^t + 1000*(L:ℝ)^t :=
      add_le_add (add_le_add (add_le_add (recBound F h)
        (g.work_bound F hlo hm hm hn)) (g.work_bound F hlo hn hn hm))
        (mul_le_mul_of_nonneg_left (dominated ht h) (by norm_num))
    _ = E * (L : ℝ)^t := by unfold E; ring
    _ ≤ E * ((2 : ℝ)^t * (N : ℝ)^t) := mul_le_mul_of_nonneg_left hw hE.le
    _ = _ := (mul_assoc _ _ _).symm

end Schur
end FastLDMI.MM
