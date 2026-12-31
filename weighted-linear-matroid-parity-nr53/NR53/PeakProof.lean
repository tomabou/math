import NR53.PeakTest
import NR53.TwigWire
import NR53.TwigExact
import NR53.PeakProgram
import NR53.BundleRenewPrune
import NR53.PeakClipped
import NR53.LadderLaneShifts

/-! A contender is precisely a saved passive direction not already designated by the primary header. -/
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

theorem rival_test (v : MapData F) (i k a : ℕ) (h : Reserve.Header) (e : k = v.1.2.1 i) :
    rivalTest i k (pointAt v i).1 h a = true ↔
      (rateAt v i = 1 ∧ a ≠ 0) ∧ ¬ (wideAt v i = true ∨ h.1 = i) := by
  subst k
  simp only [rivalTest,rateAt,pointAt,wideAt,Bool.and_eq_true,Bool.not_eq_true']
  split_ifs <;> simp_all
  tauto

theorem pivotAt (h : c.chart = litData (hopBack x).1.1) (s : Pause F) (i : Fin n) :
    branchAt (c.surface s) i.val = (w.childHub i).val :=
  (branch_point h s i.val).trans (w.next.root.lit.hub i)

variable (p : Scanned u s d₀ T t e j m l) (h : c.chart = litData (hopBack x).1.1)
  (enoughLog : logFactor n ≤ c.β)
include p y h enoughLog

theorem Scanned.rival_iff (i : Fin n) :
    rival (c.drawer s) i.val = true ↔
      y.savedAt (c.parents s) i ∧ ¬Chosen y.guide d₀.M i := by
  have t : Reserve.Strand.savedAt (c.drawer s) i.val = c.parents s i.val :=
    p.exact_parent y h enoughLog i
  change rivalTest i.val (branchAt (c.surface s) i.val) (Reserve.Strand.inspect (c.surface s)
    i.val).1 (headerAt (c.surface s) i.val) (Reserve.Strand.savedAt (c.drawer s) i.val) = true ↔ _
  rw [p.inspect_eq h enoughLog,header_point,p.office_ok.card_eq,t,
    rival_test _ _ _ _ _ (branch_point h _ _),y.view.speed,y.view.full]
  simp only [Chosen,Look.savedAt,title,Fin.val_inj]

end

/-! A contender improves the primary priority strictly and has an actual extra contact. -/
section
variable (p : Scanned u s d₀ T t e j m l) (h : c.chart = litData (hopBack x).1.1)
  (enoughLog : logFactor n ≤ c.β)

include p y h enoughLog

theorem Scanned.gain (a : rival (c.drawer s) i.val = true) :
    c.award (d₀.M (w.afterHubs.ofAxis i)).pin.val < c.award i.val ∧
      ∃ k, Extra y.guide d₀.L i k := by
  obtain ⟨⟨_,l⟩,o⟩ := (p.rival_iff y h enoughLog i).mp a
  rw [parents,stored_at,p.response_at y,ite_eq_right o] at l
  split at l
  next v =>
    refine ⟨v,?_⟩
    rcases p.ledger_min y h enoughLog i with ⟨b,_⟩|⟨⟨k,t,_⟩,_⟩
    · rw [b,Recall.limit] at l
      split at l <;> exact (l rfl).elim
    exact ⟨k,t⟩
  exact (l rfl).elim

theorem Scanned.compete (a : rival (c.drawer s) i.val = true) :
    y.savedAt (c.parents s) i ∧ ¬y.res.full (w.afterHubs.ofAxis i) ∧
      c.award (d₀.M (w.afterHubs.ofAxis i)).pin.val < c.award i.val := by
  obtain ⟨z,q⟩ := (p.rival_iff y h enoughLog i).mp a
  exact ⟨z,fun g => q (.inl g),(p.gain y h enoughLog a).1⟩

end

/-! All contenders fit in the billed prefix. The maximum at every nonempty key is exact. -/
section

def bestList (c : w.ScanEnv) (s : Pause F) := leaders (c.drawer s)

variable (p : Scanned u s d₀ T t e j m l) (h : c.chart = litData (hopBack x).1.1)
  (enoughLog : logFactor n ≤ c.β)
include p y h enoughLog

theorem Scanned.within_prefix (a : rival (c.drawer s) i.val = true) :
    i.val < extentOf (c.drawer s) := by
  obtain ⟨j,q⟩ := (p.gain y h enoughLog a).2
  have b : Reserve.occurs (once (c.poolAt s)) j.val :=
    (p.targets_at y enoughLog).mpr ⟨j,(extra_iff y).mpr q.1,rfl⟩
  exact reached b (i.isLt.trans_eq (surface_size h s).1.symm) (p.row_room y h enoughLog j q)

theorem Scanned.best_at (i : Fin n) :
    (c.bestList s (w.childHub i).val = 0 ∧
      ∀ j : Fin n, rival (c.drawer s) j.val = true → w.childHub j ≠ w.childHub i) ∨
    ∃ j : Fin n, rival (c.drawer s) j.val = true ∧ w.childHub j = w.childHub i ∧
      c.bestList s (w.childHub i).val = j.val+1 ∧
      ∀ k : Fin n, rival (c.drawer s) k.val = true → w.childHub k = w.childHub i →
        c.award k.val ≤ c.award j.val := by
  let d := c.drawer s
  have key : ∀ j : Fin n, branchAt d.1 j.val = (w.childHub j).val := pivotAt h s
  rcases ByKey.winner (branchAt d.1) (rival d) (Reserve.Strand.score d.1 d.2.1)
      (fun j => j+1) (extentOf d) (w.childHub i).val with ⟨e,q⟩|⟨j,l,a,b,r,g⟩
  · exact .inl ⟨e,fun j u v => q _ (p.within_prefix y h enoughLog u) u
      ((key j).trans (congrArg Fin.val v))⟩
  have z : extentOf d ≤ n := (reach_le ..).trans_eq (surface_size h s).1
  let v : Fin n := ⟨j,l.trans_le z⟩
  refine .inr ⟨v,a,Fin.ext ((key v).symm.trans b),r,?_⟩
  intro k u w
  rw [← score_point (c:=c) s]
  exact g k.val (p.within_prefix y h enoughLog u) u ((key k).trans (congrArg Fin.val w))

end

/-! The stage key identifies the unique passive axis on a full part and the primary header on a narrow part. -/
section

def winnersAt (c : w.ScanEnv) (s : Pause F) (b : Mem ℕ) :=
  choosePin (c.drawer s) b

theorem narrow_key (a : ¬y.res.full (w.afterHubs.ofAxis i)) :
    y.guide.stage.pin i = w.childHub i := by
  change (if y.res.full (w.afterHubs.ofAxis i) then _ else _) = _
  exact ite_eq_right a

theorem narrow_same (v : w.childHub i = w.childHub d) :
    w.afterHubs.ofAxis i = w.afterHubs.ofAxis d :=
  (w.afterHubs.own _).symm.trans ((congrArg w.afterHubs.ofAxis v).trans (w.afterHubs.own _))

theorem narrow_part (v : w.childHub i = w.childHub d) :
    y.parts.ofAxis i = y.parts.ofAxis d :=
  y.same_cluster.mpr (congrArg y.guide.pin (narrow_same v))

variable (p : Scanned u s d₀ T t e j m l) (h : c.chart = litData (hopBack x).1.1)
  (enoughLog : logFactor n ≤ c.β)
include p y h enoughLog

theorem Scanned.wide_winner (a : y.res.full (w.afterHubs.ofAxis i))
    (b : Mem ℕ) (g : y.guide.velocity i = 1) :
    c.winnersAt s b (y.guide.stage.pin i).val = i.val := by
  have z : y.guide.stage.pin i = i := by
    have t := (y.guide.hot i).mpr a
    rw [y.guide.speed,t] at g
    split_ifs at g <;> first | assumption | contradiction
  rw [z]
  have e : broadAt (c.surface s) i.val = true :=
    (p.broad_point h enoughLog i).trans ((y.view.full i).mpr a)
  exact ite_eq_left e

theorem Scanned.narrow_winner (a : ¬y.res.full (w.afterHubs.ofAxis i)) (b : Mem ℕ) :
    c.winnersAt s b (y.guide.stage.pin i).val =
      if b (w.childHub i).val = 0 then (d₀.M (w.afterHubs.ofAxis i)).pin.val
      else b (w.childHub i).val-1 := by
  have e : ¬broadAt (c.surface s) (w.childHub i).val = true := by
    rw [p.broad_point h enoughLog,y.view.full,childHub,w.afterHubs.own]
    exact a
  rw [narrow_key y a]
  change (if broadAt (c.surface s) _ then _ else if _ then (headerAt (c.surface s) _).1 else _) = _
  rw [ite_eq_right e,header_point,p.office_ok.card_eq,childHub,w.afterHubs.own]
  rfl

end

/-! No sweep over unchanged primary pins is required. A challenger strictly beats the default at its own key. -/
section

def selectedPins (c : w.ScanEnv) (s : Pause F) := c.winnersAt s (c.bestList s)

variable (p : Scanned u s d₀ T t e j m l) (h : c.chart = litData (hopBack x).1.1)
  (enoughLog : logFactor n ≤ c.β)
include p y h enoughLog

theorem Scanned.peaks : y.PeakPins c.award (c.parents s) (c.selectedPins s) := by
  intro i q
  by_cases a : y.res.full (w.afterHubs.ofAxis i)
  · exact ⟨i,rfl,q,p.wide_winner y h enoughLog a _ q.1,le_rfl⟩
  have g : ¬rival (c.drawer s) i.val = true → (d₀.M (w.afterHubs.ofAxis i)).pin = i := by
    intro t
    by_contra r
    exact t ((p.rival_iff y h enoughLog i).mpr ⟨q,not_or.mpr ⟨a,r⟩⟩)
  rw [selectedPins,p.narrow_winner y h enoughLog a]
  rcases p.best_at y h enoughLog i with ⟨e,z⟩|⟨j,t,v,d,b⟩
  · rw [ite_eq_left e,g (fun u => z _ u rfl)]
    exact ⟨i,rfl,q,rfl,le_rfl⟩
  rw [d,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  obtain ⟨r,_,l⟩ := p.compete y h enoughLog t
  refine ⟨j,narrow_part y v,r,rfl,?_⟩
  by_cases u : rival (c.drawer s) i.val = true
  · exact b i u rfl
  rw [narrow_same v,g u] at l
  exact l.le

theorem Scanned.slimmer (r : u.N = 0)
    (f : ∀ i : Fin n, y.guide.velocity i = 1 →
      old i.val = clipped y (c.parents s) (c.selectedPins s) i) :
    y.Memorized (w.nextOrder y d₀) c.award old ∧ y.PeakPins c.award old (c.selectedPins s) :=
  peaks_only (p.parents_ok y h enoughLog r) (p.peaks y h enoughLog) f

end

/-! Keeping just the peak parent in each stage preserves both the maximum and the witness requirements. -/
section

def slim (c : w.ScanEnv) (s : Pause F) := Reserve.Strand.retain (c.drawer s) (c.bestList s)

variable (p : Scanned u s d₀ T t e j m l) (h : c.chart = litData (hopBack x).1.1)
  (enoughLog : logFactor n ≤ c.β)
include p y h enoughLog

theorem Scanned.stage_point (i : Fin n) :
    Reserve.Strand.stageAt (c.drawer s) i.val = (y.guide.stage.pin i).val := by
  rw [← y.lane_head i c.β]
  change (if broadAt (c.surface s) i.val then (Reserve.Strand.inspect (c.surface s) i.val).1.1.1
    else branchAt (c.surface s) i.val) = _
  rw [p.broad_point h enoughLog,p.inspect_eq h enoughLog,branch_point h]
  rfl

theorem Scanned.slim_eq (i : Fin n) :
    c.slim s i.val = clipped y (c.parents s) (c.selectedPins s) i := by
  have t : Reserve.Strand.savedAt (c.drawer s) i.val = c.parents s i.val :=
    p.exact_parent y h enoughLog i
  rw [slim,Reserve.Strand.retain,p.stage_point y h enoughLog,t]
  rfl

theorem Scanned.slim_spec (r : u.N = 0) :
    y.Memorized (w.nextOrder y d₀) c.award (c.slim s) ∧
      y.PeakPins c.award (c.slim s) (c.selectedPins s) :=
  p.slimmer y h enoughLog r (fun i _ => p.slim_eq y h enoughLog i)

end

end NR53.Front.Look.ScanEnv
