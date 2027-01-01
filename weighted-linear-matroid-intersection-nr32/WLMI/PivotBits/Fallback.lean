import WLMI.PivotBits.FallbackReduced
import WLMI.Trials.Screen

/-!
# Typed deterministic fallback, restriction and original-field verification

The result is uniform in the decoded proposal, the auxiliary state, the
multiplication scheme and every random binary column used for padding.
-/
noncomputable section
namespace WLMI.PivotBits.Solver
open WLMI.Model WLMI.Height
variable {K Z : Type} [Field K] [DecidableEq K] {r n b L v : ℕ}
    {g : Gauge K} {D F : Tab K r n}

/-- Every possible input to the guarded verdict, including proposals from
unsuccessful trials. The hypothesis of `Border.sound` is only needed for
correctness of a positive answer. The height estimate holds on rejection too. -/
theorem verdict (P : Gauss.Scheme K (2*r) L) (hr : 0 < r)
    (R : MM.Product K r (Dummy.size r n) r v) (x : Dummy.Points r)
    (hd : Table g (Matrix.of D) b) (hf : Table g (Matrix.of F) b)
    (w : Wt n) (z : Z) (y : Flag.SignedPrice (Dummy.size r n)) :
    let E := Gauss.eliminate P hr le_rfl le_rfl
    let p := Uniform.padded x D F w
    let q := result (Skin.decodeCode (K:=K) (Border.first hr n) r) y
    let ans := result (Uniform.verdict (n:=n) (Z:=Z) E hr R) ((p,z),y)
    Review P hr R g p 0 q b ∧
    ans = result (Border.judge (n:=n) E R) (p,q) ∧
    ∀ a, ans = some a → Border.honest D F w a := by
  refine ⟨review P hr R _ _ _ (hd.dummy true x) (hf.dummy false x),?_,?_⟩
  · simp only [result_eq]
  · intro a he
    rw [result_eq] at he
    exact Border.sound _ he

end WLMI.PivotBits.Solver
