import NR15.Flag.SummitBase

/-! The rectangular replay overhead at exponent one half.
Only the short side enters this exponent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR15.Run NR15.Root
open scoped Classical
namespace Size
variable {f g u v : Fun} {a b : Size → ℕ}


def T (x : Size) := P x*S x
def J (x : Size) := D x*S x
theorem PT (x : Size) : P x ≤ T x :=
  le_mul_of_one_le_right (zero_le_one.trans x.oneP) x.oneS
theorem JT (x : Size) : J x ≤ T x :=
  mul_le_mul_of_nonneg_right x.DP (zero_le_one.trans x.oneS)
theorem TD (x : Size) : T x * D x ≤ A x := by unfold A B T; rw [mul_right_comm]
theorem JP (x : Size) : J x * P x ≤ A x := by unfold A B J; rw [mul_comm,← mul_assoc]
theorem oneA (x : Size) : 1 ≤ A x := x.oneB.trans x.BA

theorem root (h : ∀ x, a x + 1 ≤ 8 * x.r) :
    Bud (fun x => Loom.factor (1/4) (a x)) S := by
  refine ⟨8,0,fun x => ⟨?_,?_⟩⟩
  · exact zero_le_one.trans (Loom.factor_one (by norm_num : (0:ℝ)<1/4) _)
  dsimp only
  rw [Loom.factor,show (1:ℝ)/4+1/4=1/2 by norm_num,pow_zero,mul_one]
  have w : ((a x+1:ℕ):ℝ) ≤ (8:ℝ) * D x := by unfold D; exact_mod_cast h x
  refine (Real.rpow_le_rpow (by positivity) w (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [Real.mul_rpow (by norm_num) (zero_le_one.trans x.oneD)]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (8:ℝ)) (by norm_num : (1:ℝ)/2≤1)).trans_eq
      (Real.rpow_one _)) (zero_le_one.trans x.oneS)

theorem fee (h : Bud (fun x => (a x:ℝ)) u)
    (lo : ∀ x, 1 ≤ u x) (hi : ∀ x, u x ≤ P x)
    (k : ∀ x, b x+1 ≤ 8*x.r) :
    Bud (fun x => 60*Script.fee (1/4) (a x) (b x)) (fun x => u x*S x) := by
  have w := (h.lift hi).logs.plus Bud.one
  exact (small 60).byL (((w.byL w).byL (h.plus (Bud.one.lift lo))).times (root k))

theorem mainP : Bud (fun x => Wave.basis (1/4) x.N x.R false) T := by
  exact fee (b:=fun x => quota x.R) pale oneP (fun _ => le_rfl) fun x => by
    have := x.pos;have := x.rbound; dsimp [quota]; omega

theorem mainD : Bud (fun x => Wave.basis (1/4) x.N x.R true) J := by
  exact fee (b:=fun x => quota x.R) dark oneD DP fun x => by
    have := x.pos;have := x.rbound; dsimp [quota]; omega

theorem mainS :
    Bud (fun x => 60*Script.fee (1/4) (dark_limit x.N x.R) 1) J :=
  fee (b:=fun _ => 1) single oneD DP fun x => by have := x.pos; dsimp; omega

end Size
end NR15.Flag.Ordered.Bottom.Pass.Summit
