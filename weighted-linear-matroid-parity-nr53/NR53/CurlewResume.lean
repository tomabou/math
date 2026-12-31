import NR53.CurlewKeys
import NR53.SkylarkFixed

/-! The stored head of each active group, its side directory and its tags continue to refer to the same axes. -/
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
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Pulse.Journal EchoCheck Reserve.Strand
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)

namespace Stilled
variable {y} (a : Stilled w y)

include a

theorem heads {tips : Mem ℕ} (h : w.HeadsAt ρ₀ tips) : y.HeadsAt ρ₀ tips := by
  constructor
  · intro j u
    obtain ⟨i,b,k,h⟩ := h.valid j u
    exact ⟨i,(a.act i).mpr b,by rw [a.pin,k],h⟩
  intro i u
  obtain ⟨j,b,k,l,h⟩ := h.head i ((a.act i).mp u)
  exact ⟨j,(a.act j).mpr b,(a.same j i).mpr k,l,by rw [a.pin,h]⟩

theorem regime {z : Layers} (h : Regime w z) : Regime y z := by
  unfold Regime
  rw [a.pin]
  refine ⟨h.1,h.2.1,?_⟩
  intro s k
  simpa only [OnSide,a.rate,show y.dye = w.dye from rfl] using h.2.2 s k

theorem peaks {α : TagTable} {tags labels pins : Mem ℕ}
    (h : StoredPeaks w ρ₀ base₀ α tags labels pins) :
    StoredPeaks y ρ₀ base₀ α tags labels pins := by
  refine ⟨⟨h.table.start,h.table.zero,h.table.one,?_,?_⟩,a.memo h.memo,?_,?_⟩
  · exact fun i t => h.table.range i ((a.act i).mp t)
  · exact fun i t => h.table.read i ((a.act i).mp t)
  · simpa only [PeakPins,savedAt,a.rate,a.same,a.pin] using h.peak
  · simpa only [Aligned,savedAt,a.rate,a.pin] using h.aligned

theorem panel {d : PriceIndex} {p : GroupPanel F} (h : PanelFor w d p) :
    PanelFor y d p :=
  ⟨h.links,by rw [a.pin]; exact h.active,h.outside⟩

end Stilled

/-! After a successful test the only arithmetic operation in the controller is an increment of the time counter. -/
section

def resumeQuiet (s : Continuation F) (t : ℕ) : Continuation F :=
  (s.1,s.2.1,s.2.2.1,s.2.1.1.1.1,tickClock s.2.2.2.2.1 t,s.2.2.2.2.2)

theorem fixed_resumeQuiet {s : X → Continuation F} {t : X → ℕ}
    (a : Fixed F s) (b : Fixed F t) : Fixed F (fun x => resumeQuiet (s x) (t x)) :=
  a.fst.pair (a.snd.fst.pair (a.snd.snd.fst.pair (a.snd.fst.fst.fst.fst.pair
    ((fixed_tickClock a.snd.snd.snd.snd.fst b).pair a.snd.snd.snd.snd.snd))))

theorem Carries.counts (a : Carries w level₀ base₀ ρ₀ T₀ v₇) :
    CountsFor w (scopeOf v₇) := by
  refine ⟨a.regime.1.toFiled,?_⟩
  intro i
  change Log.member v₇.1.1 i.val = true ↔ _
  rw [a.file.member_iff]
  simp [ranksIn]

include y in
theorem Carries.quiet (a : Carries w level₀ base₀ ρ₀ T₀ v₇) (s : Stilled w y) :
    Carries y level₀ base₀ ρ₀ T₀ (resumeQuiet v₇ (elapsed x)) := by
  have j := s.ranked a.ranked
  refine ⟨j,y.timetables j,a.inj,?_,?_,s.heads a.tips,s.regime a.regime,
    a.bins,s.peaks a.peaks,s.group a.regime.1,a.prices.advance a.counts,s.panel a.panel⟩
  · obtain ⟨r,h⟩ := a.timed
    exact ⟨r,fun i b => h i ((s.act i).mp b)⟩
  rw [← s.kept]
  exact a.file

theorem quiet_slots (a : slotSafe level₀ (steps₀+1) n v₇) :
    slotSafe level₀ steps₀ n (resumeQuiet v₇ t) :=
  (runway_next (Nat.le_add_right _ _)).trans a

end

end NR53.Front.Look.ScanEnv
