import NR53.AxleSample
import NR53.StrandDelivered

/-! Every valid coordinate can be read from the paused scan, with no materialized next-state map. -/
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

def physical (x : Cabinet F) (s : Pause F) :=
  asOffice (litData (hopBack x).1.1) s.1.1

theorem Scanned.sample_eq (p : Scanned u s d₀ T t e j m l)
    (h : CoversBends s n src) (r : logFactor n ≤ c.β) (i : Fin n) :
    Reserve.Strand.sample (disclose x s src c.β) (physical x s) i.val =
      Reserve.Strand.pointAt (contact (hopBack x)) i.val := by
  obtain ⟨_,_,_,z⟩ := p.complete.1
  obtain ⟨E₀,g⟩ := visible_resolution w.afterHubs
  have f := (w.scan_closed c.ranked c.schedule E₀ z).1
  have k := w.next.root.lit
  have a : Implements w.afterHubs (physical x s) c.β d₀ := p.office_ok.rebase_ok k
  have b := Reserve.Strand.sample_eq (z:=disclose x s src c.β)
    a f g i (p.alignment h r) rfl
  exact b.trans (congrArg (fun z => Reserve.Strand.pointAt z i.val)
    (p.office_ok.publish_eq f g k))

end NR53.Front.Look.ScanEnv
