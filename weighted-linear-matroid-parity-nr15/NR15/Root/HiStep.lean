import NR15.Root.HiSignalGate
import NR15.Root.HiIncrease

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}

structure Resting (t : Stage F) (x : Digit.Frame F) (j : ℕ) : Prop where
  legal : Renew.Allowed t x x.1.1
  prepared : Snapshot.Prepared t.array.matrix t.charge (t.read x)
  marks : (t.read x).marks = (t.read x).chosen
  unique : Root.NoNeutral t.array.matrix (markedCost t.charge (t.read x).marks)
    (t.read x).dual (t.read x).chosen (t.read x).live
  place : Situated t x
  tall : Meter.tall (scale t x j) (16 * threshold t j + 2) (poles x)
  room : j < maxClock t

theorem March.rest (a : March t x j K) : Resting t x j :=
  ⟨.stay a.active.stored a.active.ready.toPrepared a.active.sums,
    a.active.ready.toPrepared,a.marks,a.unique,a.place,
    fun i => (a.tall i).trans (Nat.le_add_right _ _),a.room⟩

local notation "Σ₀" => scale t x j
local notation "y₀" => result t x s (scale t x j)
set_option maxHeartbeats 900000 in
theorem March.progress (a : March t x j K) (f : Final t x s Σ₀ K W) :
    Summit.Shift t (t.read x) (t.read y₀) (limit t x) ∧
    Resting t y₀ j ∧ load t y₀ j ≤ load t x j + penalty (10*wide t*t.rows) := by
  obtain ⟨G,z,b⟩ := a.active.sites
  have g := effect (j:=j) b a.big a.place a.grid f.path
  have u := fits (s:=s) (p:=Σ₀) b
  have e : Digit.width y₀ = Digit.width x := congrArg Prod.fst u.unchanged
  have h : Digit.height y₀ = Digit.height x := congrArg Prod.snd u.unchanged
  have w : scale t y₀ j = Σ₀ := Prod.ext rfl (Prod.ext h rfl)
  have r := prepared (s:=s) (p:=Σ₀) b
  refine ⟨action b a.big a.marks,⟨.stay u.stored_out r (u.sums a.active.sums),
    r,a.marks,a.unique.reprice _,g.correct,?_,a.room⟩,?_⟩
  · unfold poles
    rw [e,w]
    exact extra_tall g a.tall
  unfold load poles
  rw [e,w]
  exact extra_time g (total_volume a.active)

end Glide
end NR15.Root.High
