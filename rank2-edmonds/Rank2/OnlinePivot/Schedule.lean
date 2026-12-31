import Rank2.OnlinePivot.Pass
import Rank2.PivotLocal.Schedule

/-! Fixed three-pass schedule, including the restart counter in each pass. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Rank2.OnlinePivot.Given
open Online PivotLocal

variable {Q l z d n p m r : ℕ} {R : UniformMM.Config}

theorem low : ScaleAt 44 200 := by constructor <;> decide
theorem mid : ScaleAt 53 213 := by constructor <;> decide
theorem high : ScaleAt 56 225 := by constructor <;> decide

noncomputable def schedule (g : Given Q l R) (h : Stage.Size d n p m l)
    (hr : r = Scale.radius Q m) (B : ℕ) : Walk d n p m :=
  ((g.pass h hr low B 398).seq (g.pass h hr mid 100 312)).seq (g.pass h hr high 100 294)

theorem schedule_ok (g : Given Q l R) (h : Stage.Size d n p m l)
    (hr : r = Scale.radius Q m) (B : ℕ) :
    ∃ t, Rapid d n p m (B*r^398) (100*r^288) (length B r) t
      (PivotLocal.price g.G g.C g.P d m r) (g.schedule h hr B) ∧
      ((38*r^905+t:ℕ):ℝ) ≤ cost B g.C g.D * Rates.base r 1198 g.δ := by
  obtain ⟨t₁,h₁,u₁⟩ := g.pass_ok h hr low B 398 312 800
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t₂,h₂,u₂⟩ := g.pass_ok h hr mid 100 312 294 877
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t₃,h₃,u₃⟩ := g.pass_ok h hr high 100 294 288 904
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨_,(h₁.seq h₂).seq h₃,?_⟩
  have hu' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by rw [hr];exact Scale.unit Q m)
  have hu := (pow_le_pow_right₀ hu' (by decide : 905 ≤ 1198)).trans
    (Rates.pad hu' g.δ_pos 1198)
  simp only [cost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num)) (add_le_add (add_le_add u₁ u₂) u₃)

def scheduleEC (s : Guard (Given Q l R))
    (e : OnlineLocal.Executes s.spec.plan z) (h : Stage.Size d n p m l)
    (hr : r = Scale.radius Q m) (B : ℕ) :
    EC (s.spec.schedule h hr B) (stepPrice Q z d n p m+18) 5 :=
  ((passEC s e h hr low B 398).seq (passEC s e h hr mid 100 312)).seq
    (passEC s e h hr high 100 294)

end Rank2.OnlinePivot.Given
