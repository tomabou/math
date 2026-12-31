import NR53.GustProgram
import NR53.GustMin
import NR53.ResumeAdvance
import NR53.TwigStamp
import NR53.BundleRenewOutput
import NR53.TwigOffice
import NR53.TwigDecide
import NR53.TwigReader

/-! Funding for the sparse minimum table is bounded by the same event and activity count as the order edit. -/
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

section

def ledger (c : w.ScanEnv) (s : Pause F) := entries (c.surface s) (c.poolAt s)

variable (p : Scanned u s d₀ T t e j m l) (h : c.chart = litData (hopBack x).1.1)
  (enoughLog : logFactor n ≤ c.β)
include p y h enoughLog

theorem Scanned.tab_cost :
    tabWork (c.surface s) (c.poolAt s) ≤ c.changes := by
  have v := p.target_total y enoughLog
  have l := p.target_length y enoughLog
  have a := Nat.mul_le_mul v p.query_limit
  have b := Nat.le_mul_of_pos_right ((c.poolAt s).2.1.1+1) c.speed_pos
  rw [tabWork,(surface_size h s).1,(surface_size h s).2]
  have g : (c.poolAt s).2.1.1+1+3*ratePairs n x ≤ 240*(c.events.1+ratePairs n x+1) := by
    omega
  change (c.poolAt s).2.1.1 + volumeOf _ _ (c.targets s) * _ + 1 ≤ _
  apply le_trans _ (Nat.le_add_left _ _ : _ ≤ c.changes)
  apply le_trans _ (Nat.mul_le_mul_right c.speed (Nat.le_add_left ..))
  rw [Nat.add_right_comm]
  exact (Nat.add_le_add b a).trans (by rw [← Nat.add_mul];exact Nat.mul_le_mul_right _ g)

theorem Scanned.ledger_min (i : Fin n) :
    MinOf (Extras y.guide d₀.L d₀.order i) (c.ledger s i.val) :=
  p.all_min y h enoughLog i

end

/-! Detect insertion in constant work by the sentinel already maintained by the earliest-position loop. -/
section

include y in
theorem Scanned.is_added (p : Scanned u s d₀ T t e j m l) (r : logFactor n ≤ c.β)
    (i : Fin n) :
    (c.poolAt s).2.2.1 i.val < n+2 ↔ i ∈ extrasOf y d₀ := by
  rw [p.pool_eq r]
  have h := p.covers
  change (Cue.choice (Cue.fold n (c.selected s) (cueAt s x) (c.selected s).1) i.val).1 < n+2 ↔ _
  rw [← Log.Renew.coord,← p.granted y h]
  constructor
  · intro b
    rcases (Cue.breaks n (c.selected s) (cueAt s x) (c.selected s).1 i.val).1 with g|⟨k,l,o,_⟩
    · rw [g] at b
      exact b.false.elim
    exact ⟨_,⟨k,l,rfl⟩,o⟩
  rintro ⟨k,v,g⟩
  let j' : Fin n := ⟨k,h.bound k v⟩
  have t := p.bound_early y (i:=j') g
  exact ((Cue.best v g t).2 k v g).trans_lt t

end

/-! The mathematical order interface reads exactly one timestamp, only at active coordinates. -/
section

def onDemand (c : w.ScanEnv) (s : Pause F) :=
  virtualOrder (c.surface s) (c.poolAt s)

variable (p : Scanned u s d₀ T t e j m l) (h : c.chart = litData (hopBack x).1.1)
  (enoughLog : logFactor n ≤ c.β)
include p y h enoughLog

theorem Scanned.active_stamp (i : Fin n) (a : y.guide.active i) :
    (c.onDemand s).2.1 i.val + 2 = (Recall.tag y.guide d₀.L d₀.order i).1 := by
  change timestamp (Reserve.Strand.lengthOf (c.surface s)) i.val ((c.poolAt s).2.2.1 i.val)
    (whenOn s.1.1.1 i.val) + 2 = _
  rw [timestamp,(surface_size h s).1,Recall.tag]
  by_cases q : i ∈ extrasOf y d₀
  · rw [ite_eq_left ((p.is_added y enoughLog i).mpr q),layout_added y q,
      p.first_time y enoughLog q]
    rfl
  have b := (stay_iff y).mpr ⟨a,mt (extra_iff y).mpr q⟩
  have g := (mem_filter.mp (p.stays y b)).2
  rw [ite_eq_right (mt (p.is_added y enoughLog i).mp q),p.stamp_of,ite_eq_left g,
    ← p.stable y b]
  rfl

theorem Scanned.correct_table :
    Accurately y d₀ (c.onDemand s) (c.ledger s) :=
  ⟨p.active_stamp y h enoughLog,p.ledger_min y h enoughLog⟩

end

/-! The strip and its normalized view recover the old card, the priority, and the physical child key. -/
theorem header_point (s : Pause F) (i : ℕ) :
    headerAt (c.surface s) i = Reserve.card (c.office s) c.β i := by
  rw [headerAt,surface_chart]
  rfl

theorem score_point (s : Pause F) :
    Reserve.Strand.score (c.surface s) c.book = c.award :=
  same_priority (h:=settings x n c.β c.J c.tree (badgeAll c.tree) c.base)
    c.supply_ok.1 c.chart

theorem branch_point (h : c.chart = litData (hopBack x).1.1) (s : Pause F) (i : ℕ) :
    branchAt (c.surface s) i = (contact (hopBack x)).1.2.1 i := by
  change c.chart.2.1 i = _
  rw [h]
  rfl

theorem Scanned.broad_point (p : Scanned u s d₀ T t e j m l)
    (h : c.chart = litData (hopBack x).1.1) (r : logFactor n ≤ c.β) (i : Fin n) :
    broadAt (c.surface s) i.val = wideAt (contact (hopBack x)) i.val := by
  rw [broadAt,p.inspect_eq h r]
  rfl

/-! The physical point query gives the same answer code as the primary and insertion merge. -/
section

def parents (c : w.ScanEnv) (s : Pause F) :=
  c.stored s (c.onDemand s) (c.ledger s)

variable (p : Scanned u s d₀ T t e j m l) (h : c.chart = litData (hopBack x).1.1)
  (enoughLog : logFactor n ≤ c.β)
include p y h enoughLog

theorem Scanned.exact_parent (i : Fin n) :
    (Reserve.Strand.answer (c.surface s) c.book (c.poolAt s) (c.ledger s) i.val).2 =
      c.parents s i.val := by
  rw [parents,stored_at,Reserve.Strand.answer,traceAt,header_point,score_point,
    branch_point h,p.broad_point h enoughLog i,(surface_size h s).1]
  rfl

theorem Scanned.parents_ok (r : u.N = 0) :
    y.Memorized (w.nextOrder y d₀) c.award (c.parents s) :=
  p.saved y (p.correct_table y h enoughLog) r

end

/-! The coefficient of the stored potential is held fixed while additional paid operations are appended. -/
def Financed (c : w.ScanEnv) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (C K : ℕ) (g : Log.Book)
    (s : Pause F) (q : ℕ) :=
  ∃ T, Log.Shows c.height T g y.dye y.ranksIn (w.nextOrder y v) ∧
    g.1.2 = (fileOf s).1.2 + #(extrasOf y v) ∧
    q+C*storage y c.β c.height c.speed (w.nextOrder y v) T ≤ C*c.fundsAt + K*c.changes

theorem Advances.fund (a : Advances c y d₀ C g s t) :
    Financed c y d₀ C C g s t := by
  obtain ⟨T,u,v,p⟩ := a
  exact ⟨T,u,v,by rwa [← Nat.mul_add]⟩

theorem Financed.more (a : Financed c y d₀ C K g s t) (b : τ ≤ k*c.changes) :
    Financed c y d₀ C (K+k) g s (t+τ) := by
  obtain ⟨T,u,v,p⟩ := a
  refine ⟨T,u,v,?_⟩
  rw [Nat.add_mul,← Nat.add_assoc,Nat.add_right_comm t τ]
  exact Nat.add_le_add p b

end NR53.Front.Look.ScanEnv
