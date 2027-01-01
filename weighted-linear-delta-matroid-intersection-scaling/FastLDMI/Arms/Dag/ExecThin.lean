import FastLDMI.Arms.Dag.Part

/-! # Costed execution at an unreachable target -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {s t w r A L J R : Finset I} {i j k a b c : I} {φ ψ : I → I}
    {M : I → Symbol I K} {ρ : I → K} {P Q : Script I K}
    {x y : Symbol I K} {d : Order I} {n : ℕ}

def seen (A : Finset I) (x : Symbol I K) :=
  decide (x.f ≠ 0 ∨ ∃ i ∈ A, x.r i ≠ 0)

omit [Fintype I] [LinearOrder I] in
@[simp] theorem seen_iff : seen A x ↔ Ordinary A (x.atRow 0) := decide_eq_true_iff
omit [Fintype I] [LinearOrder I] in
@[simp] theorem unseen_iff : seen A x = false ↔ ¬Ordinary A (x.atRow 0) := decide_eq_false_iff_not

inductive ExecThin (d : Order I) (M : I → Symbol I K) (A : Finset I) (x y : Symbol I K) :
    Finset I → Finset I → Script I K → ℕ → Prop
  | done {L} : d.last (L \ A) (x.atRow 0) (x.atRow 0) = none →
      ExecThin d M A x y L L (.lift A y (.say x.e))
        (charge d [.inner L A x,.simple,.done])
  | step {L J P i n} : d.last (L \ A) (x.atRow 0) (x.atRow 0) = some i →
      ExecThin d M A x y (L.erase i) J P n →
      ExecThin d M A x y L J (.fork (.add i (.lift A y (.say (M i).e))) P)
        (charge d [.inner L A x,.retire L i,.simple,.enter,.keepOut,.done]+n)

theorem Thin.run (v : Thin M A x y L J P) (d : Order I) : ∃ n, ExecThin d M A x y L J P n := by
  induction v with
  | done h => exact ⟨_,.done ((d.quiet _ _).mpr h)⟩
  | step h _ ih =>
    obtain ⟨n,r⟩ := ih
    exact ⟨_,.step ((d.high _ _ _).mpr h) r⟩

theorem ExecThin.valid (v : ExecThin d M A x y L J P n) :
    Thin M A x y L J P ∧ n ≤ fee d * P.size := by
  induction v with
  | @done L h =>
    refine ⟨.done ((d.quiet _ _).mp h),?_⟩
    exact (charge_le _ _ (by simp)).trans
      (Nat.le_mul_of_pos_right _ (by simp [Script.size]))
  | @step L J P i n h _ ih =>
    refine ⟨.step ((d.high _ _ _).mp h) ih.1,?_⟩
    refine (Nat.add_le_add (charge_le _ _ (by simp)) ih.2).trans ?_
    simp only [Script.size,Nat.mul_add,Nat.mul_one]
    omega

end FastLDMI.Arms.Dag
