import NR53.LapwingPriceRates
import NR53.LapwingPriceReserve
import NR53.LapwingLookIntake
import NR53.TieLabGuardLabels
import NR53.TieLabFeedShelf
import NR53.InitLabPeriodStrideFirst

/-! Restrict the proof witnesses to reachable inputs. Execution itself is uniform on the exposed tapes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
  {b d : Board F}
  {X : Snapshot x.1.rows x.1.pairs x.2.1}
  {T₀ : I → ℝ} {Q₀ : I → ℕ}
open Renew Period.Stock.Meter
variable {i : Call F}
variable {H : ℕ}
  {s t : Frame i} {j : ℕ}
open Wedge.Spin.Deferred.Ledger Hidden
variable {E : ℕ}
variable {Z W : Type} {v : I → Visit F} {src : I → Z} {middle : I → W}

def due (δ : ℝ) (a : Visit F) := opening δ a.1.u a.1.N
def delay (a : Visit F) := logFactor (200*a.1.N)

def Correct (δ : ℝ) (E : ℕ) (a : Visit F) (y : Reply a.1) :=
  due δ a ≤ y.2.2 ∧
  Passage δ (200*a.1.N) (due δ a) (repairFee E a.1.u a.1.N)
    a.2.val y.1 y.2.1 y.2.2

def Serve (δ : ℝ) (E : ℕ) (v : I → Visit F) (src : I → Z) : Prop :=
  ∃ y : ∀ j, Reply (v j).1, (∀ j, Correct δ E (v j) (y j)) ∧
    Paced F src (fun j => returned (y j)) (fun j => (y j).2.2) (fun j => delay (v j))

theorem Serve.before (s : Serve δ E v middle)
    (p : Paced F src middle (fun i => due δ (v i)) (fun i => delay (v i))) :
    Serve δ E v src := by
  obtain ⟨y,h,q⟩ := s
  exact ⟨y,h,(p.mono (fun i => (h i).1)).seq q⟩

theorem Serve.wrap (h : 0 < δ)
    (s : Serve δ E (fun a : Visit F => a) (fun a => a.2.val.read)) :
    Nonempty (Solver F δ) := by
  obtain ⟨y,g,p⟩ := s
  let f (i : Call F) (t : Frame i) := if a : Active t then y ⟨i,t,a⟩ else (t,true,0)
  have a (j : Visit F) : f j.1 j.2.val = y j := dite_eq_left j.2.property
  have b : Paced F (fun j : Visit F => j.2.val.read)
      (fun j => returned (f j.1 j.2.val)) (fun j => (f j.1 j.2.val).2.2)
      (fun j => logFactor (200*j.1.N)) := by
    simp only [a]
    exact p
  let r : Runner F δ 200 (opening δ) (repairFee E) :=
    ⟨f,fun i t e => by
      rw [show f i t = y ⟨i,t,e⟩ from dite_eq_left e]
      exact (g ⟨i,t,e⟩).2,b⟩
  exact ⟨r.solver (rates F h E)⟩

/-! Branch on a paid scalar test and use the exact fee of the branch followed. -/
theorem Serve.split {flag : I → Bool}
    (test : Paced F src flag (fun i => due δ (v i)) (fun i => delay (v i)))
    (yes : Serve δ E (fun i : {i // flag i = true} => v i) (fun i => src i))
    (no : Serve δ E (fun i : {i // flag i ≠ true} => v i) (fun i => src i)) :
    Serve δ E v src := by
  obtain ⟨y,w,a⟩ := yes
  obtain ⟨z,q,b⟩ := no
  let f (i : I) : Reply (v i).1 := if l : flag i = true then y ⟨i,l⟩ else z ⟨i,l⟩
  have d (i : I) : Correct δ E (v i) (f i) := by
    unfold f
    split
    · exact w ⟨i,by assumption⟩
    exact q ⟨i,by assumption⟩
  have m (i : {i // flag i = true}) : f i = y i := dite_eq_left i.property
  have n (i : {i // flag i ≠ true}) : f i = z i := dite_eq_right i.property
  refine ⟨f,d,Paced.split (fun i => (d i).2.funds) (test.mono (fun i => (d i).1)) ?_ ?_⟩
  · simp only [m]
    exact a
  simp only [n]
  exact b

/-! Restart the physical directory without changing the numerical snapshot or the period counter. -/
section
open Restitch Phys Phys.Bands.Level
variable {a : I → Settings} {z : I → State F} {slots : I → Slim.Start F}
  {size : I → ℕ}

abbrev Sheet (F : Type) := Feed.Plain F × Slim.Start F
abbrev Desk (F : Type) := (Sheet F × Settings) × Motor.State

def Frame.clean (s : Frame i) := Broad.clean s.setting s.data
def Frame.sheet (s : Frame i) := Broad.slots s.setting s.data
def Frame.masked (s : Frame i) := screened s.setting s.clean
def Frame.probe (s : Frame i) := observeNow s.masked s.clean
def Frame.paint (s : Frame i) := fresh s.masked s.clean
def Frame.book (s : Frame i) := Booking.original s.setting s.clean s.sheet
def Frame.desk (s : Frame i) : Desk F := ((s.book,s.masked),s.motor)

theorem Coherent.clean_now (q : Coherent s) :
    Current s.setting i.x.1.matrix (markedCost i.c s.snap.marks) s.snap.dual s.clean :=
  (Broad.after q.now).1

theorem Coherent.clean_space (q : Coherent s) : Room s.setting s.clean i.N :=
  Broad.space q.now q.room

theorem Coherent.clean_labels (q : Coherent s) :
    Restart.Oriented s.snap.chosen s.clean.2.1.2.2 s.clean.2.1.2.1 := by
  have m : Guard.Labels s.setting s.data := by
    rw [Guard.Labels,q.selected]
    exact q.labels
  rw [← q.selected]
  exact m.stationary q.now

theorem Coherent.clean_ink (q : Coherent s) :
    Restart.Oriented (Rescan.selected s.setting s.clean) s.clean.2.1.2.2 s.clean.2.1.2.1 := by
  have a : Rescan.selected s.setting s.clean = s.snap.chosen := q.selected
  rw [a]
  exact q.clean_labels

theorem Coherent.shelf (q : Coherent s) :
    Feed.Shelf s.clean.2 i.u i.N s.sheet :=
  Broad.shelf q.now q.room q.light q.depth

theorem Coherent.screened_current (q : Coherent s) :
    Current s.setting i.x.1.matrix (markedCost i.c (marked s.setting)) s.snap.dual s.clean := by
  rw [q.marks]
  exact q.clean_now

theorem Coherent.intake (q : Coherent s) (l : s.probe = true) :
    Center.Enter s.masked s.clean s.paint i.N i.x.1.matrix i.c s.snap.dual :=
  enter_on_start q.screened_current q.clean_space (Feed.refreshed_light q.now q.room)
    (Feed.refreshed_depth q.now q.room) l

end

end NR53.Branched.Rescan.Outer.MiddleRun
