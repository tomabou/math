import Rank2.Uniform.Choice
import Rank2.Static.Build

/-! One joint contract, quantified over the true generated program. -/
set_option autoImplicit false
namespace Rank2.Synth
open BudgetInt Assembly Pencil Polynomial

abbrev Family := ∀ (n p m : ℕ), Bool → Solver n p m

def Contract (ε : ℝ) (f : Family) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
    let q := f n p m full
    Normal.Simple (2+n+p+m) q ∧
    (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (h : K → ℕ),
      let R := q.run h a
      R.val.1 = rank a (Support.all m) ∧
      R.work ≤ q.longest ∧ (q.longest:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) +
        (width m:ℝ)^((if full then 7/2 else 599/200)+ε)) ∧
      (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2 ∧ Pencil.First a R.val.2)) ∧
    (∀ a : Data n p m ℚ, (q.run bits a).peak ≤ P.eval (inputLength a))

variable {s : ℕ} {ε : ℝ}

theorem charges (hs : Covered s) (he : slack s ≤ ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
      (allowance hs n p m full : ℝ) ≤
        D*((extent n p m:ℝ)^(9/4+ε)+(width m:ℝ)^(exponent full ε)) := by
  obtain ⟨k,hk,hg⟩ := id hs
  obtain ⟨D,hD,hd⟩ := tune_rate s k hk
  refine ⟨D,hD,fun n p m full => ?_⟩
  have h := Normal.budget_mono (m := m) (tune_work s (best_le hs hg n p m full) n p m full)
  refine (Nat.cast_le.mpr h).trans ((hd n p m full).trans ?_)
  have hn : (1:ℝ) ≤ extent n p m := by exact_mod_cast (show 1 ≤ extent n p m by unfold extent;omega)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Real.rpow_le_rpow_of_exponent_le hn (add_le_add_right he _))
    (Real.rpow_le_rpow_of_exponent_le (width_one _) (add_le_add_right he _))) hD.le

theorem peaks (hs : Covered s) :
    ∃ P : ℕ[X], ∀ (n p m : ℕ) (full : Bool) (a : Data n p m ℚ),
      ((make hs n p m full).run bits a).peak ≤ P.eval (inputLength a) := by
  obtain ⟨k,_,hg⟩ := id hs
  obtain ⟨P,hp⟩ := BudgetInt.height (tune s k)
  refine ⟨P,fun n p m full a => ?_⟩
  apply build_peak
  intro hn hu
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (tune_limit s (best_le hs hg n p m full) n p m)) _).trans (hp n p m hn hu a)

theorem contract (hs : Covered s) (he : slack s ≤ ε) : Contract ε (make hs) := by
  obtain ⟨D,hD,hd⟩ := charges hs he
  obtain ⟨P,hp⟩ := peaks hs
  refine ⟨D,P,hD,fun n p m full => ?_⟩
  have ht := setting_ok hs n p m full
  refine ⟨build_simple ht,?_,hp n p m full⟩
  intro K _ _ a h
  obtain ⟨hr,_,ho⟩ := build_correct ht a h
  exact ⟨hr,Code.work_le _ _ _,(Nat.cast_le.mpr (build_longest ht)).trans (hd n p m full),ho⟩

end Rank2.Synth
