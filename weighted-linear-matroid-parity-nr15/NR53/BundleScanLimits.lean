import NR53.BundleScanTrace
import NR53.LadderRankMachine

/-! Pay for the actual rank entries and the selected light sublists from the terminal index. -/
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

theorem Scanned.entries (p : Scanned u s d₀ T t e j m l) :
    e ≤ 2*m+7*l+(4*c.events.1+4*c.lastMass d₀+1) := by
  obtain ⟨_,_,_,_,_,_,_,r,z,_,rfl,_⟩ := p.history
  exact Nat.add_le_add r.size.2 z.size

include y in
theorem Scanned.fans (p : Scanned u s d₀ T t e j m l) :
    c.lastMass d₀ ≤ 2*c.events.1+6*ratePairs n x := by
  obtain ⟨_,_,_,h⟩ := p.complete.1
  have l := w.ranked_fan y h c.β c.ranked c.schedule
  unfold lastMass
  omega

theorem Scanned.sublist (p : Scanned u s d₀ T t e j m l) :
    m + y.lightFund ≤ w.lightFund + (2*c.events.1+6*ratePairs n x) := by
  have bd := p.fans y
  obtain ⟨z,_,_,_,_,_,_,r,p₀,_⟩ := p.history
  have eq := (Reserve.seed_more ..).trans p₀.lists
  have b : z.fee ≤ c.lastMass d₀ + lightCost (setup x n c.β) (flagsAt x n) :=
    (frontFee_mono p₀.index _ _ c.ranks (le_refl z.N)).trans
      (frontFee_le eq (setup x n c.β) (flagsAt x n) c.ranks _)
  have l := w.light_budget y w.flags_halved c.β
  have := r.size.1
  omega

theorem Scanned.checks (p : Scanned u s d₀ T t e j m l) :
    j + y.testFund (w.nextOrder y d₀) ≤ w.testFund c.ρ + 12*ratePairs n x := by
  obtain ⟨_,_,_,h⟩ := p.complete.1
  exact w.checked_budget y c.ranked c.schedule c.inj h (p.played.checked w)

end NR53.Front.Look.ScanEnv
