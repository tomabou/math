import NR53.GustOnce
import NR53.AxleWire
import NR53.LadderExtraWork

/-! The physical grant coordinates are exactly the extras, and their distinct contact scans are covered by the activation bound. -/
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
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}

variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}

open Reserve.Strand

def targets (c : w.ScanEnv) (s : Pause F) := Reserve.Strand.once (c.poolAt s)

include y
theorem Scanned.target_names (p : Scanned u s d₀ T t e j m l) (r : logFactor n ≤ c.β) :
    Log.Renew.ids (c.poolAt s).2.1 = axes (extrasOf y d₀) := by
  rw [p.pool_eq r]
  exact (p.queues y p.covers).1.inserted

theorem Scanned.targets_at (p : Scanned u s d₀ T t e j m l) (r : logFactor n ≤ c.β) :
    Reserve.occurs (c.targets s) k ↔ ∃ i ∈ extrasOf y d₀, i.val = k := by
  rw [targets,once_occurs,p.target_names y r,axes,mem_image]

theorem Scanned.target_total (p : Scanned u s d₀ T t e j m l) (r : logFactor n ≤ c.β) :
    volumeOf x.1.1.1.1.1.2 n (c.targets s) ≤ 3*ratePairs n x := by
  obtain ⟨_,_,_,z⟩ := p.complete.1
  rw [targets,once_total (p.target_names y r)]
  exact (Nat.le_add_left ..).trans (w.scan_payment c.ranked c.schedule y z)

theorem Scanned.target_length (p : Scanned u s d₀ T t e j m l) (r : logFactor n ≤ c.β) :
    (c.poolAt s).2.1.1 ≤ 6*c.events.1 + 12*ratePairs n x := by
  rw [p.pool_eq r]
  exact (p.queues y p.covers).2.2.trans ((Cue.restrict_size ..).trans (p.short y))

end NR53.Front.Look.ScanEnv
