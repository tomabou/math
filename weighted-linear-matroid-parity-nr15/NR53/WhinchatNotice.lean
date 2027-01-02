import NR53.NightingalePublish
import NR53.TanagerDecision

/-! Inputs for an internal state update. The old intermediate matrix is used for the test and the new boundary matrix for the illuminated grid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Incremental
open Finset Front Front.Look Front.Look.ScanEnv Front.Look.ScanEnv.Initial
open Front.Archive.Wide Alarm Skew Skew.Hubs Wedge Phys.Bands
open Reserve Reserve.Strand OrderTree Front.Pulse.Journal
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {a : Track F} {j n m i k s l t d K C N : ℕ} {J : Issuer F}
  {g : Device F} {π : Alarm.Relay.Scan F} {R : Mem Alarm.Relay.State} {δ : ℝ}
  {p : StartCode F} {b : Forward F} {c : BoardCode F}
  {x old : Cabinet F} {U H : Type} [Fintype U] {D : Family F (Fin n) U}
  {L : Hubs D H} {P : H → FamilyOut F (Fin n)} {w : Look L x P}
  {ρ : Fin n → ℕ} {S : Finset ℕ} {base : Mem ℕ} {v : Continuation F}
  {e : Ids} {u : Reserve.Strand.Shears F} {q : Initial.Ledger F}
  {r : Mem F} {h : Mem (Pile F)} {A : PriceIndex}
variable {z : Process F} {o : Recorder F} {f : Rates.Program F} {i₀ : Visit z j}

abbrev LampIn (F : Type) := (Continuation F × Held.Frame F) × ℕ × (ℕ × ℕ) × Mem ℕ

def lampAt (v : Continuation F) (x : Cabinet F) (r : Held.Frame F) : LampIn F :=
  ((v,r),elapsed x,(hopBack x).1.1.1.1.1,(hopBack x).1.1.1.1.2.1)

structure Projector (F : Type) [Field F] [DecidableEq F] where
  make : LampIn F → Scope.Plate F
  fixed : Fixed F make
  project : ∀ {n J m : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U}
      {R : Hubs D H} {P : H → FamilyOut F (Fin n)} {x : Cabinet F} {w : Look R x P}
      {base : Mem ℕ} {ρ : Fin n → ℕ} {S : Finset ℕ} {v : Continuation F}
      {r : Held.Frame F}, Carries w J base ρ S v → x.1.1.1.1.1.2 ≤ n →
    Scope.Drawn m (hopBack x).1.1 r →
    (litData (hopBack x).1.1).2.2.1 = Scope.shine m (make (lampAt v x r))

def Visit.alert (i : Visit z j) (o : Recorder F) (p : Projector F) : Alert F :=
  (((litData (hopBack i.x).1.1).2.2.2,p.make (lampAt i.v i.x (z.a.frame (j+1)))),
    z.record j,elapsed i.x,(i.items o).2,i.roots o)

theorem Visit.shines (i : Visit z j) (h : Valid z b c) :
    Scope.Drawn z.a.capacity (hopBack i.x).1.1 (z.a.frame (j+1)) := by
  obtain ⟨_,t⟩ := h.source
  rw [i.next_stamp]
  exact t.shown _ i.lt

theorem Visit.scheduled (i : Visit z j) (o : Recorder F)
    (p : Projector F) (h : Valid z b c) :
    Scheduled i.w z.a.capacity (i.alert o p) := by
  have a := i.released o h
  have l := i.listed o
  have t := i.along.rows.ge.trans i.along.bounded
  exact ⟨⟨rfl,p.project i.index t (i.shines h),⟨_,i.message h⟩,rfl,
    a.2.1,l.1,l.2.le⟩,a.2.2⟩

theorem Visit.live (i : Visit z j) (h : Valid z b c) (d : j+1 < z.a.stops) :
    elapsed i.x < leftTime i.x := by
  have r : 0 < leftTime (hopBack i.x) := by
    rw [i.next_stamp]
    exact Track.positive_steps h.toRuns.sound.script _ d
  rw [Look.spent] at r
  exact Nat.lt_of_sub_pos r

end NR53.Phys.Uncut.Timeline.Track.Incremental
