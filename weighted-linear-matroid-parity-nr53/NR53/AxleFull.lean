import NR53.AxleEvery
import NR53.RollGrowth
import NR53.AxleDevice

/-! The sparse component display and the existing numerical panel give a reusable query interface at the scan rate. -/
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

def surface (c : w.ScanEnv) (s : Pause F) : Reserve.Strand.Surface F :=
  (disclose x s (c.selected s) c.β,(Panel.dropGrid c.chart,s.1.1),c.plate,c.dim)

theorem surface_chart (s : Pause F) :
    Reserve.Strand.picture (c.surface s) = c.chart := by
  change putGrid (Panel.dropGrid c.chart) (shine c.dim c.plate) = c.chart
  rw [← c.grid]
  rfl

theorem Scanned.inspect_eq (p : Scanned u s d₀ T t e j m l)
    (q : c.chart = litData (hopBack x).1.1) (r : logFactor n ≤ c.β) (i : Fin n) :
    Reserve.Strand.inspect (c.surface s) i.val =
      Reserve.Strand.pointAt (contact (hopBack x)) i.val := by
  rw [Reserve.Strand.inspect,surface_chart,q]
  exact p.sample_eq p.covers r i

theorem Scanned.query_limit (p : Scanned u s d₀ T t e j m l) :
    Reserve.Strand.queryRate (c.surface s) ≤ c.speed := by
  change access (depthOf s) + c.β + (c.dim+1) ≤ c.speed
  rw [p.depth]
  unfold speed rate explicitRate
  omega

end NR53.Front.Look.ScanEnv
