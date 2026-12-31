import NR53.SkylarkIdle
import NR53.RackCosts

/-! Rebase the time intercept at touched keys and recompute residuals only for members listed in the edit log. -/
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

def nextIntercept (a b : PriceIndex) (p : PriceClock) (k : ℕ) :=
  groupPrice a p k - (p.1:ℤ)*groupSlope b k

def nextResidual (a b : PriceIndex) (p : PriceClock) (i : ℕ) :=
  readQuote a p i - signedAt i (b.1.1 i) (groupPrice a p (b.1.1 i))

def rezone (a b : PriceIndex) (p : PriceClock) (d : Ids) : PriceClock :=
  (p.1,overWrite p.2.1 (nextIntercept a b p) (stamps a.1.1 b.1.1 d).1,
    overWrite p.2.2 (nextResidual a b p) d)

variable {a₇ b₇ : PriceIndex}

include y in
theorem rezone_group (f : CountsFor w a₇) (g : CountsFor y b₇)
    (l : ListsAxes d A) (e : ∀ i ∉ A, w.guide.stage.pin i = y.guide.stage.pin i)
    (r : ∀ i ∉ A, w.guide.active i ↔ y.guide.active i) (p : PriceClock) (i : Fin n) :
    groupPrice b₇ (rezone a₇ b₇ p d.1) (b₇.1.1 i.val) =
      groupPrice a₇ p (b₇.1.1 i.val) := by
  rw [g.1.key]
  simp only [groupPrice,rezone,overWrite_read]
  split
  · simp only [nextIntercept,groupPrice,sub_add_cancel]
  next u => rw [quiet_slope y f g l e r u]

end NR53.Front.Look.ScanEnv
