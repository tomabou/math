import NR15.Boot.CloseCost
import NR15.Boot.StartCost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boot

open NR53 NR15.Digit NR15.Flag NR15.Tier.Study Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F} {k n h j : ℕ} {σ δ : ℝ}

def initial (F : Type) [Field F] [DecidableEq F] : Close.Arrival F 7 where
  degree := 7
  delay := 1
  last := result
  state t := slim (by norm_num : (0:ℝ) < 1/2) t _
  empty t := ((starts t).finished (by norm_num : (0:ℝ) < 1/2)).2.1
  paid := ((paid_prepare (by norm_num : (5/4:ℝ)<7) 7).paced _).seq paid_result

def Proven (F : Type) [Field F] [DecidableEq F] (σ : ℝ) : Prop :=
  ∃ p : Passes F σ, Nonempty (Tier.Study.Record p)

theorem base (F : Type) [Field F] [DecidableEq F] : Proven F 7 :=
  (initial F).available (by norm_num)

theorem Proven.goal {ε : ℝ} (p : Proven F (3/2+ε)) (h : 0 < ε) : Goal F ε := by
  obtain ⟨q,_⟩ := p
  exact of_passes h q

theorem Proven.increase (p : Proven F σ) (h : σ ≤ δ) : Proven F δ := by
  obtain ⟨q,⟨z⟩⟩ := p
  let y : Passes F δ :=
    ⟨q.degree,q.delay,q.next,q.valid,q.cost.mono (fun t => rate_mono t.pos h le_rfl)⟩
  exact ⟨y,⟨z.x,z.completed,z.eq,z.degree,
    z.paid.mono (fun t => rate_mono t.pos h le_rfl), z.delay, z.small,z.factor,z.short⟩⟩

theorem baseline (F : Type) [Field F] [DecidableEq F] : Goal F (11/2) :=
  Proven.goal (by rw [show (3/2:ℝ)+11/2=7 by norm_num]; exact base F) (by norm_num)


end NR15.Boot
