import Rank2.Synth.Language
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Quantifier-free truth and falsity are unchanged by embedding a field
in its algebraic closure. This includes the zero branch of inversion. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate
namespace Lift
variable {K L : Type} [Field K] [Field L]

theorem term (f : K →+* L) (x : ℕ → K) (s : Tm) :
    s.eval (f ∘ x) = f (s.eval x) := by
  induction s <;> simp_all [Tm.eval,map_inv₀]

theorem formula [DecidableEq K] [DecidableEq L] (f : K →+* L) (x : ℕ → K) (p : Fml) :
    p.holds (f ∘ x) ↔ p.holds x := by
  have he : theory (f ∘ x) = theory x := by
    funext s t
    apply Bool.eq_iff_iff.mpr
    simp only [theory,decide_eq_true_iff,term,f.injective.eq_iff]
  simp only [Fml.holds,he]

end Lift

theorem lift_iff (z : Bool) (p : Fml) :
    (∀ (K : Type) [Field K] [DecidableEq K] [IsAlgClosed K],
      (z = true → CharZero K) → ∀ x : ℕ → K, p.holds x) ↔
    ∀ (K : Type) [Field K] [DecidableEq K] (x : ℕ → K),
      (z = true → CharZero K) → p.holds x := by
  classical
  constructor
  · intro h K _ _ x hz
    apply (Lift.formula (algebraMap K (AlgebraicClosure K)) x p).mp
    apply h
    intro he
    have := hz he
    infer_instance
  · intro h K _ _ _ hz x
    exact h K x hz

end Rank2.Synth.Eliminate
