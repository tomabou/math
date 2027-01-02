import NR53.WheatearCost
import NR53.CurlewKeys
import NR53.RecordWireStop
import NR53.ClockShortDeadline
import NR53.UncutDirect
import NR53.SparseUpdateNames
import NR53.WispExact
import NR53.ReserveGatherCost

/-! Compare the clock to the actual deadline and check the returned correction flag. Every negative decision uses a strict drop in pulseBase. -/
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
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Pulse.Journal EchoCheck
variable {c₇ : PriceIndex} {p₇ : PriceClock} {ζ₇ : Held.Frame F} {σ₇ : Stream.Stamp}
  {I : Type*} {T : I → ℝ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
  {δ₈ : ℕ} {z₁ : Ids} {f₁ : Mem F}

section

def allowFast (t deadline : ℕ) (ok : Bool) := decide (t < deadline) && ok

def trialFast (s : Spot F) (deadline : ℕ) := allowFast s.1.2 deadline (checkSpot s).1

theorem allowFast_iff {u : Bool} :
    allowFast t δ₈ u = true ↔ t < δ₈ ∧ u = true := by simp [allowFast]

theorem trialFast_iff (a : Carries w level₀ base₀ ρ₀ T₀ v₇)
    (v : Between (armed x) (Held.view ζ₇)) (l : elapsed x < leftTime x) :
    trialFast (spot x v₇ ζ₇ d₈) (Alarm.deadline (armed x)) = true ↔
      EchoCheck.closed (climb x) = true ∧ (Look.corrections x d₈).1 = true := by
  rw [trialFast,allowFast_iff]
  change elapsed x < _ ∧ _ ↔ _
  rw [← w.seals_iff l]
  exact and_congr_right fun z => by rw [check_eq a v z]

include y in
theorem trial_charge (a : Carries w level₀ base₀ ρ₀ T₀ v₇)
    (v : Between (armed x) (Held.view ζ₇)) (l : elapsed x < leftTime x)
    (o : Output π₆ x d₈) :
    (if trialFast (spot x v₇ ζ₇ d₈) (Alarm.deadline (armed x)) then 0 else 1) +
        y.pulseBase ≤ w.pulseBase := by
  have q := (w.pulseBase_step y).1
  split
  · omega
  next g =>
    have ne : y.pulseBase ≠ w.pulseBase :=
      fun s => g ((trialFast_iff a v l).mpr (w.no_decline y o s))
    omega

include w in
theorem permit_fast (z₀ : Held.Frame F) (o : Output π₆ x d₈) (z : EchoCheck.closed (climb x) = true)
    (h : (Look.corrections x d₈).1 = true) : Unchanged x n := by
  let a : Film F := ((n,0),(0,fun _ => 0),
    (fun _ => ((Scope.plate x.1.1 z₀,fun _ => 0),fun _ => (0,0))),fun _ => (0,d₈))
  obtain ⟨dev,_⟩ := Uncut.Timeline.direct F
  exact ⟨⟨a,dev,x,fun _ => true⟩,0,rfl,fun _ => ⟨z,_,w.read_corrections o z h⟩,rfl⟩

end

/-! Record a duplicate-free list of active corrections. Discard virtual addresses and zero coefficients by scalar tests. -/
def dualEnds (d : Alarm.Record) : Ids :=
  (d.1+d.1,tab 0 (d.1+d.1) (fun k => SparseUpdate.code d k - 1))

theorem dualEnds_hit (h : SparseUpdate.Listed n d₈ f₁) (b : k < n) (p : f₁ k ≠ 0) :
    occurs (dualEnds d₈) k := by
  by_contra v
  apply p
  apply h _ b
  intro j l e
  apply v
  exact ⟨j,l,by simp [dualEnds,tab,l,e]⟩

def keepAt (n : ℕ) (f : Mem F) (i : ℕ) : Bool :=
  if i < n then !decide (f i = 0) else false

def retained (n : ℕ) (f : Mem F) (d : Ids) : Shears F :=
  (f,Reserve.gather (keepAt n f) Reserve.blank d)

theorem retained_ok (h : ∀ i : Fin n, f₁ i.val = w.guide.coeff i)
    (p : ∀ k < n, f₁ k ≠ 0 → occurs z₁ k) : ShearsFor w (retained n f₁ z₁) := by
  refine ⟨h,(gather_spec _ blank_exact _).1,?_⟩
  ext k
  rw [← Cue.occurs_iff,Log.Renew.axes,mem_image]
  change hit (Reserve.gather _ Reserve.blank _) k ↔ _
  rw [clear_gather]
  simp only [keepAt]
  constructor
  · rintro ⟨_,v⟩
    by_cases a : k < n
    · let i : Fin n := ⟨k,a⟩
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      rw [← h i]
      simpa [i,a] using v
    simp [a] at v
  rintro ⟨i,v,rfl⟩
  have u : f₁ i.val ≠ 0 := (h i).symm ▸ (mem_filter.mp v).2
  exact ⟨p i.val i.isLt u,by simp [i.isLt,u]⟩

/-! Acceptance certifies that no structural work is required and supplies the new correct shear list from the same test. -/
section

def quickShear (s : Spot F) : Shears F :=
  retained s.1.1.1.1 (checkSpot s).2 (dualEnds s.2.2)

include y in
theorem fast_read (a : Carries w level₀ base₀ ρ₀ T₀ v₇)
    (v : Between (armed x) (Held.view ζ₇)) (l : elapsed x < leftTime x)
    (o : Output π₆ x d₈)
    (r : trialFast (spot x v₇ ζ₇ d₈) (Alarm.deadline (armed x)) = true) :
    Unchanged x n ∧ ShearsFor y (quickShear (spot x v₇ ζ₇ d₈)) := by
  obtain ⟨z,h⟩ := (trialFast_iff a v l).mp r
  refine ⟨permit_fast (w:=w) ζ₇ o z h,?_⟩
  rw [quickShear,check_eq a v z]
  change ShearsFor y (retained x.1.1.1.1.1.1 _ (dualEnds d₈))
  rw [w.state.root.data.length]
  exact retained_ok (fun i => (w.fact_at y o z h i).symm)
    (fun _ b u => dualEnds_hit (SparseUpdate.listed _ _ _ _) b u)

end

end NR53.Front.Look.ScanEnv
