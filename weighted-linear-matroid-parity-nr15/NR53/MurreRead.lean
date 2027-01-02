import NR53.MurreTop
import NR53.SilentOriginPrice

/-! The lazy shift entry agrees with the reference scan, including every index beyond the array. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {a₁ a₂ : Filing} {g₁ g₂ : Log.Book} {d : Reserve.Shelf} {A : Finset (Fin n)}
variable {a₇ b₇ : PriceIndex} {k₁ : ℕ}
variable {cfg : Reserve.Config F} {β : ℕ} {p₀ : PriceClock} {raw₀ : Mem (Pile F)}
  {mask₀ : Mem Bool}

theorem local_read (q : Quoted x n a₇ p₀) (g : CountsFor w a₇)
    (e₀ : ScanSame cfg (setup x n β)) (f : Header w mask₀) (b : ReadsCoeff w raw₀) :
    localShift cfg (true,tickClock p₀ (elapsed x),mask₀) raw₀ =
      shiftsOf (shiftSource x n β) := by
  funext j
  by_cases hj : j < n
  · let i : Fin n := ⟨j,hj⟩
    have r := q.local_entry (mask₀:=mask₀) g e₀
    rw [show j = i.val from rfl,w.shift_source β i]
    change _ = ((w.guide.stage.pin i).val,if w.price (w.guide.stage.pin i) = w.price i
      then w.peel.coeff i else 0)
    have u := e₀.shape
    have hu : cfg.2.2.1 = n := congrArg (fun s => s.2.1) u
    simp only [localShift,hu,e₀.key,w.lane_head,r,Bool.and_eq_true,decide_eq_true_eq,
      f (w.guide.stage.pin i),opening_self,i.isLt,true_and]
    by_cases o : w.opening (w.parts.ofAxis i)
    · simp [o,b i o]
    simp [o,(w.peel.trivial i o).1]
  have h : cfg.2.2.1 = n := congrArg (fun s => s.2.1) e₀.shape
  simp [localShift,e₀.key,h,hj,shiftsOf,shiftSource,transferCell,directPrice,shiftCell,releasedCoeff,shortPile,
    tab_out _ _ (Nat.le_of_not_gt hj),blankPile]

end NR53.Front.Look.ScanEnv
