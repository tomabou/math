import NR53.OrioleAdvance
import NR53.SparseUpdateTransfer

/-! A skipped event comes with a no-opening certificate and the correct reading after the step. The new physical key vector is already the current group directory. -/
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

section

def Unchanged (x : Cabinet F) (n : ℕ) :=
  ∃ (plan : Reel F) (k : ℕ), plan.state k = x ∧ plan.Permitted n k ∧ plan.skip k = true

include w in
theorem quiet_keys {u : Filing} (a : LiveGroups w.guide.stage.pin u)
    (h : EchoCheck.closed (climb x) = true) : u.1 = (hopBack x).1.1.1.1.2.1 := by
  have e : Stream.pins (Stream.beginAt x) = (hopBack x).1.1.1.1.2.1 :=
    SparseUpdate.next_aligned (σ:=Stream.beginAt x) w (Stream.initially x) h
  rw [← e]
  funext j
  by_cases z : j < n
  · exact (a.key ⟨j,z⟩).trans (SparseUpdate.pin w (Stream.initially x) ⟨j,z⟩).symm
  rw [a.outside j (le_of_not_gt z),(Stream.initially x).keys]
  change 0 = tab 0 x.1.1.1.1.1.1 (pinAt x.1.1.1.1 (contact x)) j
  simp [tab,w.state.root.data.length,z]

end

/-! Only the partition and guide fields used by the continuation are transported. No matrix equality is required. -/
section

structure Stilled (w : Look R x P) (y : Look w.peel.hubs (hopBack x) w.peel.parts) :
    Prop where
  pin : y.guide.stage.pin = w.guide.stage.pin
  act : ∀ i, y.guide.active i ↔ w.guide.active i
  rate : ∀ i, y.guide.velocity i = w.guide.velocity i
  same : ∀ i j, y.parts.ofAxis i = y.parts.ofAxis j ↔ w.parts.ofAxis i = w.parts.ofAxis j
  ranked : ∀ {ρ}, Ranked w.guide ρ → Ranked y.guide ρ
  memo : ∀ {ρ base r}, w.Memorized ρ base r → y.Memorized ρ base r
  group : ∀ {u}, LiveGroups w.guide.stage.pin u → u.1 = (hopBack x).1.1.1.1.2.1
  kept : w.ranksIn = y.ranksIn
  potential : ∀ ρ β, fund y β ρ ≤ fund w β ρ

include y in
theorem Unchanged.still (a : Unchanged x n) : Stilled w y := by
  obtain ⟨q,k,r,d,m⟩ := a
  have t := d m
  rw [r] at t
  obtain ⟨h,_,f⟩ := t
  have g : w.ranksIn = y.ranksIn := by
    ext i
    simp only [ranksIn,mem_filter,mem_univ,true_and,w.still_active y f]
  have key : Stream.pins (Stream.beginAt x) = (hopBack x).1.1.1.1.2.1 :=
    SparseUpdate.next_aligned (σ:=Stream.beginAt x) w (Stream.initially x) h
  have pin : y.guide.stage.pin = w.guide.stage.pin := by
    funext i
    apply Fin.ext
    rw [← y.pin,← SparseUpdate.pin (σ:=Stream.beginAt x) w (Stream.initially x),key]
    have z : markAt (contact (hopBack x)) i.val = (hopBack x).1.1.1.1.2.1 i.val :=
      f.mark i.val (i.isLt.trans_eq y.state.root.data.length.symm)
    simp only [pinAt,z,ite_self]
  exact ⟨pin,w.still_active y f,w.still_rate y f,
    w.frozen_cluster y h f,fun p => w.frozen_rank y h f p,fun p => w.frozen_memo y h f p,
    fun u => quiet_keys u h,g,fund_skipped y r d m g⟩

end

/-! No new potential is needed for a skipped event. Each term either decreases or keeps the same value. -/
section

include y in
theorem quiet_reserve (p : Scanner F) (s : Stilled w y) (o : Ordered n x) :
    p.reserveAt y level₀ dim₀ ρ₀ T₀ ≤ p.reserveAt w level₀ dim₀ ρ₀ T₀ := by
  obtain ⟨⟨_,δ⟩,⟨f⟩⟩ := available_proof w
  have a : axisReserve y ≤ axisReserve w :=
    (Nat.le_add_left _ _).trans (drop_reserve y δ o f)
  have b : y.dueSum ≤ w.dueSum :=
    (Nat.le_add_right _ _).trans (w.pay_roots y)
  have g : depthSum y ≤ depthSum w :=
    (Nat.le_add_left _ _).trans (depthSum_step y)
  have z := s.potential ρ₀ (logFactor n)
  unfold Scanner.reserveAt deposit occupied eventRoom groupRoom RoomFor storage wallet stock
    memoryReserve patchCredit parentCredit editReserve
  rw [show (hopBack x).1.1.1.1.1.2 = x.1.1.1.1.1.2 from rfl]
  gcongr

end

end NR53.Front.Look.ScanEnv
