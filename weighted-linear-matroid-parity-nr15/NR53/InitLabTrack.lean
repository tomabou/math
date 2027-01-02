import NR53.InitLabDeposits
import NR53.AvocetResult
import NR53.BundleTrackOutput

/-! Summing all components of the potential leaves a fixed coefficient depending only on the chosen scanner. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders Reserve.Strand
variable {F X : Type} [Field F] [DecidableEq F] {n m d k i j J l t dim : ℕ}
  {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {ρ : Fin n → ℕ} {S : Finset ℕ}
  {z : Carried F} {base : Mem ℕ} {g : Log.Book} {b : Mem ℕ × Mem ℕ}
  {u : Layers} {o : Bins}
open Front.Pulse.Journal Reserve.ByKey
variable {σ : Stream.Stamp} {ds : List Alarm.Record} {f : Grid F}
variable {N s events misses : ℕ} {δ : ℝ}

def initialFactor (p : Scanner F) :=
  p.C*5665516000000 + p.M*840000000 + p.A*200 + p.B*169 +
    (p.D₁*840000000+p.E*5691160000000)

theorem Bounds.initial (h : Bounds x n k d m N s) (p : Scanner F) :
    p.initialCost x n (scanHeight n k) (2*s) (Log.fillCost n (scanHeight n k)) ≤
      initialFactor p*totalWork m N s := by
  have a := Nat.mul_le_mul_left p.C h.credit
  have b := Nat.mul_le_mul_left p.M h.due_work
  have c := Nat.mul_le_mul_left p.A (h.transfer h.axis)
  have d := Nat.mul_le_mul_left p.B (h.transfer h.shelf)
  have e := Nat.mul_le_mul_left p.D₁ h.due_work
  have f := Nat.mul_le_mul_left p.E h.memo
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) d)
    (Nat.add_le_add e f)).trans_eq (by unfold initialFactor;ring)

theorem Bounds.reserve (h : Bounds x n k d m N s) (p : Scanner F)
    (w : Look R x P) (ρ : Fin n → ℕ)
    (g : prepay (scanHeight n k) S ≤ Log.fillCost n (scanHeight n k)) :
    p.reserveAt w (scanHeight n k) (2*s) ρ S ≤ initialFactor p*totalWork m N s :=
  (p.reserve_le w _ _ _ g).trans (h.initial p)

/-! Two parts of the event work are counted separately. Only a reset pays the full row term. -/
namespace Bounds
variable (h : Bounds x n k d m N s)

include h

theorem event_volume (a : l ≤ 44*(m*N)) (e : events ≤ 1728*(m*N)) :
    43000*(events+38*(x.1.1.1.1.1.2+1)*(n+1)+l)*(logFactor n+1)^2 ≤
      311320000*volumeWork m N := by
  have z := h.area
  have j : events+38*(x.1.1.1.1.1.2+1)*(n+1)+l ≤ 1810*(m*N) := by
    rw [Nat.mul_assoc]
    omega
  have b := Nat.mul_le_mul (Nat.mul_le_mul_left 43000 j) h.square
  have q : m*N*logFactor N^2 ≤ volumeWork m N :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (logFactor_pos N) (by decide))
  exact b.trans ((show 43000*(1810*(m*N))*(4*logFactor N^2) =
    311320000*(m*N*logFactor N^2) by ring).le.trans (Nat.mul_le_mul_left _ q))

theorem missed (r : misses ≤ 28*N) :
    misses*x.1.1.1.1.1.2 ≤ 28*totalWork m N s := by
  have e : misses*x.1.1.1.1.1.2 ≤ 28*(m*N) :=
    (Nat.mul_le_mul r ((Nat.le_succ _).trans h.rows)).trans_eq (by ring)
  exact e.trans (Nat.mul_le_mul_left _ ((base_volume m N).trans h.volume_le))

theorem total_one : 1 ≤ totalWork m N s := h.one.trans ((base_volume m N).trans h.volume_le)

end Bounds

/-! A single initial run pays for both the actual preparation and the potential assigned to the stored data structures. The allowance does not depend on the duration of any future event. -/
section
open Phys.Uncut.Timeline

def Funded (p : Scanner F) (w : Look R x P) (k d dim : ℕ)
    (base : Mem ℕ) (r : FirstPlan F) (t B : ℕ) : Prop :=
  let J := scanHeight n k
  r.1 = scheme n J dim x d base ∧
    ∃ S, Carries w J base (initialOrder x) S r.2 ∧ slotSafe J k n r.2 ∧
      t + p.reserveAt w J dim (initialOrder x) S ≤ B

theorem aligned (w : Look R x P) (b : Track.Entry n x base) (t : Dated x ds) :
    w.AlignedSteps base ds.length :=
  w.aligned_mono (w.begin_steps b.priority.1 (b.priority.2 false)
    (b.priority.2 true)) (w.dated_length t)

/-! Convert a physical track launch and an external column bound to the input for the initial scan. No stop count or notification is read. -/
section
open Phys.Uncut.Timeline.Track
variable {a : Track F} {π : Alarm.Relay.Scan F} {γ : Front.Look.Device F}
  {c : ℕ} {routine : Track.Routines F} {history : Mem Alarm.Relay.State}

abbrev LaunchIn (F : Type) := Track.Launch F × ℕ

def unpack (b : LaunchIn F) : RawIn F :=
  let d := b.1.1
  (((d.2.1,44*(d.1.1*b.2),10*b.2,2*d.2.2),b.1.2.2.2,b.1.2.1),b.1.2.2.1)

theorem fixed_unpack (F : Type) [Field F] [DecidableEq F] :
    Fixed F (unpack (F:=F)) := by
  have b := Fixed.var (F:=F) (X:=LaunchIn F)
  have d := b.fst.fst
  have e := (Fixed.num 44).times (d.fst.fst.times b.snd)
  have r := (Fixed.num 10).times b.snd
  have u := (Fixed.num 2).times d.snd.snd
  have p := d.snd.fst.pair (e.pair (r.pair u))
  have t := b.fst.snd
  exact (p.pair (t.snd.snd.pair t.fst)).pair t.snd.fst

theorem unpack_eq (a : Track F) (N : ℕ) :
    unpack (a.launch,N) =
      (prep a.start a.wide (44*(a.high*N)) (10*N) a.capacity a.ranking,a.grid) := rfl

theorem track_bounds (y : a.Sound) (c : a.cols ≤ N) (g : Cruise.initialMass a ≤ 10*N) :
    Bounds a.start a.wide (44*(a.high*N)) (10*N) a.high N a.window := by
  refine ⟨y.fit.cols.trans c,?_,y.fit.fit.trans c,g,le_rfl,le_rfl,y.fit.live⟩
  have r := y.fit.rows
  change a.top+1 ≤ a.high
  omega

theorem counted_stops (y : a.Sound) (e : Relay.Performs π c)
    (b : a.cols ≤ N) (g : Cruise.initialMass a ≤ 10*N) :
    a.stops ≤ 44*(a.high*N) := by
  obtain ⟨_,f⟩ := Cruise.totals e y
  have q := track_bounds y b g
  have z : a.top+1 ≤ a.high := q.rows
  have t := Nat.mul_le_mul q.wide (show 16*a.top+23 ≤ 23*a.high by omega)
  rw [show N*(23*a.high) = 23*(a.high*N) by ring] at t
  have := q.tall
  have := q.one
  omega

end

end

end NR53.Front.Look.ScanEnv.Initial
