import Rank2.OnlinePhase.Station
import Rank2.OnlineSecant.Allocation
import Rank2.Forest.Charged

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePhase
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Epoch.Loop UniformForest OnlineAssets OnlineSchedule
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s p t v l u r : ℕ} {f : Rates} {j : Design m n p} {U : Assets f d m p}


open OnlineSecant (allocation allot)
open Forest.Secant (allocate allocated)
open OnlineLocal.StationRun

def span (m : ℕ) := limit (m+1)
def reserve (m : ℕ) := span m ^ 8 * (m+1)^2
def fee (m : ℕ) := 3*(reserve m+1)
def allowance (q m : ℕ) := (q+2048)*span m

theorem span_pos (m : ℕ) : 1 ≤ span m := by unfold span limit;omega

theorem square (m : ℕ) : (m+1)^2 ≤ reserve m :=
  Nat.le_mul_of_pos_left _ (pow_pos (span_pos m) _)

theorem room (q m : ℕ) :
    q*span m ≤ allowance q m ∧ 2048 ≤ allowance q m ∧
    q*reserve m + 32*(m+1) + 200 ≤ allowance q m * (reserve m+1) := by
  have h := span_pos m
  have hr : m+1 ≤ reserve m :=
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans (square _)
  unfold allowance
  have hc := Nat.le_mul_of_pos_right (q+2048) h
  refine ⟨Nat.mul_le_mul_right _ (by omega),by omega,
    le_trans ?_ (Nat.mul_le_mul_right _ hc)⟩
  rw [Nat.add_mul,Nat.mul_succ,Nat.mul_succ]
  omega

noncomputable def phase (U : Assets f d m p) (j : Design m n p) : Meso.Phase d n p m :=
  .seq (allocate (reserve m)) (Numerical.phase U j)

noncomputable def step (U : Assets f d m p) (j : Design m 0 p) : Worker d m p :=
  fun _ _ Y k => .seq (.pair .fst (.seq .snd (allocate (reserve m)))) (Still.call Y U j k)

open Polynomial Finance

structure Evaluation (c t q : ℕ) where
  execute : ∀ d m n p (f : Guard Rates) (T : Guard (Assets f.spec d m p))
    (j : Guard (Design m n p)), Program T.spec c t → Blueprint f.spec j.spec c t →
      EC (phase T.spec j.spec) (q * Online.limit (m+1)) 0
  localStep : ∀ d m p (f : Guard Rates) (T : Guard (Assets f.spec d m p))
    (j : Guard (Design m 0 p)), Program T.spec c t → Blueprint f.spec j.spec c t →
      Works (step T.spec j.spec) (q * Online.limit (m+1)) 0

structure Certified : Prop where
  implements : ∀ c t, ∃ q, Nonempty (Evaluation c t q)
  rated : ∀ {d m n p} {f : Rates} (T : Assets f d m p) (j : Design m n p)
    {Q : ℕ[X]}, f.η ≤ 1 →
    (∀ c h, Numerical.phaseH f j c d h ≤ Q.eval (c+d+m+h)) →
    Meso.PhaseOK (phase T j) (j.gap-1)
      (Tariffs.phase (coefficient f+6) f.η m j.rate) Q
  serves : ∀ {d m p} {f : Rates} (T : Assets f d m p) (j : Design m 0 p)
    {D ε : ℝ} {Q : ℕ[X]}, f.η ≤ 1 → j.single = true →
    (∀ c h, Still.peakBound f j d c h ≤ Q.eval (c+h+m+d)) →
    (∀ Y Z : Memory m p,
      (Tariffs.still (coefficient f+6) f.η m j.block j.rate (drop Y Z) : ℝ) ≤
        Station.charge D ε Y Z) → Rated (step T j) D ε Q

end Rank2.OnlinePhase

