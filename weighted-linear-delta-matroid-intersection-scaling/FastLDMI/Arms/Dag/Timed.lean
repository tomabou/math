import FastLDMI.Arms.Dag.ExecDuel

/-! # Every control derivation runs at its interpreter time -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {s t w r A L J R : Finset I} {i j k a b c : I} {φ ψ : I → I}
    {M : I → Symbol I K} {P Q : Script I K}
    {x y : Symbol I K} {o : Order I} {n : ℕ}

theorem Duel.run (v : Duel M A φ L s i x t j J w b P) (o : Order I) :
    ∃ n, ExecDuel o M A φ L s i x t j J w b P n := by
  induction v with
  | dark a v =>
    obtain ⟨_,e⟩ := v.run o
    exact ⟨_,.dark (unseen_iff.mpr a) e⟩
  | leaf h l => exact ⟨_,.leaf (seen_iff.mpr h) ((o.none _ _ _).mpr l)⟩
  | outside h l y n v =>
    obtain ⟨_,e⟩ := v.run o
    exact ⟨_,.outside (seen_iff.mpr h) ((o.some _ _ _ _).mpr l) y (unseen_iff.mpr n) e⟩
  | omitZero h l y n _ ih =>
    obtain ⟨_,e⟩ := ih
    exact ⟨_,.omitZero (seen_iff.mpr h) ((o.some _ _ _ _).mpr l) y n e⟩
  | omitTemp h l y a n _ ih =>
    obtain ⟨_,e⟩ := ih
    exact ⟨_,.omitTemp (seen_iff.mpr h) ((o.some _ _ _ _).mpr l) y (seen_iff.mpr a) n e⟩
  | pair h l y n z _ _ ih₁ ih₂ =>
    obtain ⟨_,e⟩ := ih₁
    obtain ⟨_,f⟩ := ih₂
    exact ⟨_,.pair (seen_iff.mpr h) ((o.some _ _ _ _).mpr l) y n z e f⟩
  | temp h l y a n _ _ ih₁ ih₂ =>
    obtain ⟨_,e⟩ := ih₁
    obtain ⟨_,f⟩ := ih₂
    exact ⟨_,.temp (seen_iff.mpr h) ((o.some _ _ _ _).mpr l) y (seen_iff.mpr a) n e f⟩

theorem ExecDuel.read (v : ExecDuel o M A φ L s i x t j J w b P n) :
    Duel M A φ L s i x t j J w b P := by
  induction v with
  | dark a v => exact .dark (unseen_iff.mp a) v.valid.1
  | leaf h l => exact .leaf (seen_iff.mp h) ((o.none _ _ _).mp l)
  | outside h l y n v =>
    exact .outside (seen_iff.mp h) ((o.some _ _ _ _).mp l) y (unseen_iff.mp n) v.valid.1
  | omitZero h l y n _ ih => exact .omitZero (seen_iff.mp h) ((o.some _ _ _ _).mp l) y n ih
  | omitTemp h l y a n _ ih =>
    exact .omitTemp (seen_iff.mp h) ((o.some _ _ _ _).mp l) y (seen_iff.mp a) n ih
  | pair h l y n z _ _ ih₁ ih₂ =>
    exact .pair (seen_iff.mp h) ((o.some _ _ _ _).mp l) y n z ih₁ ih₂
  | temp h l y a n _ _ ih₁ ih₂ =>
    exact .temp (seen_iff.mp h) ((o.some _ _ _ _).mp l) y (seen_iff.mp a) n ih₁ ih₂

omit [Fintype I] [LinearOrder I] [Field K] [DecidableEq K] in
theorem Script.pos (p : Script I K) : 0 < p.size := by
  cases p <;> simp [Script.size]

theorem ExecDuel.bound (v : ExecDuel o M A φ L s i x t j J w b P n) :
    n ≤ fee o * P.size * 2 := by
  induction v with
  | dark _ v | outside _ _ _ _ v =>
    refine (Nat.add_le_add (charge_le _ _ (by simp)) v.valid.2).trans ?_
    rw [Nat.mul_two]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right (fee o) (Script.pos _)) _
  | leaf =>
    exact (charge_le _ _ (by simp)).trans
      ((Nat.le_mul_of_pos_right _ (Script.pos _)).trans (Nat.le_mul_of_pos_right _ (by decide)))
  | omitZero _ _ _ _ _ ih | omitTemp _ _ _ _ _ _ ih =>
    refine (Nat.add_le_add (charge_le _ _ (by simp)) ih).trans ?_
    simp only [Script.size,Nat.mul_add,Nat.mul_one]
    omega
  | pair _ _ _ _ _ _ _ ih₁ ih₂ | temp _ _ _ _ _ _ _ ih₁ ih₂ =>
    refine (Nat.add_le_add (Nat.add_le_add (charge_le _ _ (by simp)) ih₁) ih₂).trans ?_
    simp only [firstPart,Script.size,Nat.mul_add,Nat.mul_one]
    omega

end FastLDMI.Arms.Dag
