import NR15.Flag.GaugeSides
import NR15.Flag.Station

/-! Repricing any collection of observed pairs whose current owners
have at most k black axes. All other pairs keep their old marks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Inspect
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut NR53.Front
open NR53.Substitute.Pool NR53.Ordinary NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR53.Branched.Rescan.Renew
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Mem Bool}
  {V : Selection t.pairs} {k n h : ℕ} {δ : ℝ}
  {solver : Sparse.Input F → Sparse.Stage F}


def sheet (t : Digit.Stage F) (s : Digit.Frame F) := Renew.page t s s.1.1
def setup (t : Digit.Stage F) (s : Digit.Frame F) (u : Mem Bool) (k : ℕ) :=
  Feed.supply (sheet t s) s.2.1 u k

def amount (s : Digit.Frame F) (i : ℕ) :=
  let z := s.1.2.2.1.1
  (Nested.Seats.counts z.1.1.1.2.1 z.1.1.1.1.2).1 (label z s.1.2.2.1.2.2 i)

def send (solver : Sparse.Input F → Sparse.Stage F)
    (t : Digit.Stage F) (s : Digit.Frame F) (u : Mem Bool) (k : ℕ) : Digit.Frame F :=
  let y := sheet t s
  let b := setup t s u k
  ((s.1.1,s.1.2.1,Feed.result y (b.done solver)),
    u,b.revise solver s.1.1.1 (Chart.renew y s.2.2))

structure Allowed (t : Digit.Stage F) (s : Digit.Frame F) (u : Mem Bool)
    (k : ℕ) (V : Selection t.pairs) : Prop where
  ready : Renew.Allowed t s s.1.1
  positive : NeZero (Digit.width s)
  marks : chosen t.pairs u = align (t.read s).chosen (t.read s).marks V
  small : ∀ i ∈ V, amount s i.val ≤ k

local notation "A" => t.array.matrix
local notation "J" => Snapshot.chosen (t.read s)
local notation "S" => Snapshot.live (t.read s)
local notation "L" => Snapshot.dual (t.read s)
local notation "B" => setup t s u k
local notation "Y" => sheet t s
local notation "X" => send solver t s u k
variable (a : Allowed t s u k V)
include a

theorem Allowed.entered :
    ∃ book : Layout t.pairs S (Digit.width s),
      Feed.Entered Y B book A t.charge L J V s.1.1 := by
  let : NeZero s.1.2.2.1.1.1.1.1.1.1 := a.positive
  exact Feed.enter a.ready.initial.full a.ready.initial.ordered (Renew.masks t s.1.1)
    a.ready.changes.basis a.marks a.small

theorem Allowed.permitted : Raise.Allowed B := by
  let _ := a.positive
  obtain ⟨_,b⟩ := a.entered
  obtain ⟨_,_,t,_⟩ := b.marked
  exact t.allowed

theorem Allowed.sides (solver : Sparse.Input F → Sparse.Stage F) :
    Chart.Sides J (send solver t s u k).1.2.2.1 := by
  obtain ⟨_,b⟩ := a.entered
  exact b.sides solver (Feed.sides_press a.ready.initial.full a.ready.initial.sides
    (Renew.masks t s.1.1) a.ready.changes)

variable (issuer : Issuer F) (g : Solves solver)
include issuer g

theorem Allowed.tracks :
    Chart.Tracks A J S X.1.2.2.1 X.2.2 := by
  let _ := a.positive
  obtain ⟨_,b⟩ := a.entered
  exact b.tracks issuer g ((Feed.tracks_press a.ready.initial.full a.ready.initial.tracks
    (Renew.masks t s.1.1) a.ready.changes).recorded rfl (Feed.start_names b))

theorem Allowed.posted :
    Feed.Posted A (markedCost t.charge (chosen t.pairs u)) L J S s.1.1
      Y ((B).done solver) (Digit.width s) (Digit.height s) := by
  let _ := a.positive
  obtain ⟨_,b⟩ := a.entered
  exact b.post issuer g

theorem Allowed.stored : Digit.Stored A t.charge (t.read X) X := by
  have b := a.posted issuer g
  obtain ⟨w,x,_,_⟩ := b.complete rfl
  exact ⟨rfl,w,x,a.sides solver,a.tracks issuer g,
    b.rows.trans a.ready.initial.rows,b.size.trans a.ready.initial.span⟩

theorem Allowed.sums : Digit.Sums X :=
  ((a.posted issuer g).complete rfl).2.2.1

open Archive Restart
theorem Allowed.pristine (w : 20*(t.pairs+t.rows) ≤ n) : Renew.Fresh X n := by
  have b := a.posted issuer g
  have h : 10*Digit.width s ≤ n := by
    have z : Digit.width s ≤ 2*(t.pairs+t.rows) := a.ready.initial.span
    omega
  let y := Feed.repaired Y ((B).done solver)
  refine ⟨b.size.trans (by omega),fun i => ((file_towers y.1 i).2.trans b.count).trans h,?_,?_⟩
  · exact ((count_refresh y).trans b.count).trans h
  exact fun i => (file_towers y.1 i).1

omit issuer g in
theorem Allowed.prepared (solver : Sparse.Input F → Sparse.Stage F)
    (m : Snapshot.Prepared A t.charge (t.read s)) :
    Snapshot.Prepared A t.charge (t.read (send solver t s u k)) := by
  have v : Observe J (t.read s).marks (chosen t.pairs u) := by
    rw [a.marks]
    exact observe_align ..
  exact ⟨m.valid.observe v,m.coherent,m.nested,m.enough⟩

theorem Allowed.state (h : t.rows+t.pairs ≤ n) (m : Snapshot.Prepared A t.charge (t.read s)) :
    Station.State t X n := by
  have e := a.stored issuer g
  have v := a.sums issuer g
  have w : 1 ≤ 200*n := by have := t.bounds; omega
  exact ⟨e,v,(a.pristine issuer g (n:=200*n) (by omega)).light w (e.full.reader_ready v),
    a.prepared solver m⟩

omit issuer g in
theorem Allowed.action (solver : Sparse.Input F → Sparse.Stage F) :
    ∃ b, Snapshot.Action A t.charge (t.read s) (t.read (send solver t s u k)) b := by
  have e : t.read (send solver t s u k) = {t.read s with marks := align J (t.read s).marks V} := by
    rw [← a.marks]
    rfl
  rw [e]
  exact ⟨_,.watch V⟩

end NR15.Flag.Inspect
