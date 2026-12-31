import NR53.TieLabOuterSolver
import NR53.TieLabGuardProgram
import NR53.WideLabWindow
import NR53.WideLabRefill

/-! Tree capacity and the number of active vertices are paid for separately. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}

section
variable {b : Board F}

theorem reduced_sites {v t : ℕ} {z : Sites v} (q : z.Reduced t) : v+1 ≤ 2*t := by
  have a := q.mass
  have b := q.degree
  have c := q.active
  by_cases l : 1 < v
  · have j (i : Fin v) : 3 ≤ z.deg i + 2*z.load i := by
      have := q.positive l i
      by_cases h : z.deg i ≤ 2
      · have := q.short i h
        omega
      omega
    have s := sum_le_sum (s := univ) (fun i _ => j i)
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_id] at s
    omega
  omega

theorem Good.vertices (g : Good x c u N b) (l : Launch.Starts x c)
    (p : 0 < (view x b).live.card) :
    (view x b).vertices + 1 ≤ 2*(view x b).live.card := by
  obtain ⟨K,z⟩ := l.full
  obtain ⟨_,_,_,d⟩ := g.ready.recover z p
  rw [g.ready.exactCount]
  exact reduced_sites d

end

/-! Install a stationary pivot before a dual movement. -/
section
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

section

abbrev Port (F : Type) := Mem ℤ × Input F

def transmit (x : Launch.Task F) (u : ℕ) (b : Board F) : Port F :=
  (x.1.2.2,input x u b)

structure Trip (F : Type) [Field F] [DecidableEq F] where
  x : Launch.Task F
  c : Fin x.1.pairs → ℤ
  u : ℕ
  N : ℕ
  b : Board F
  scope : Scope x c u N
  good : Good x c u N b
  active : 0 < (view x b).live.card
  room : 165 ≤ N
  boundedArea : ∀ Y cnt, Snapshot.Prefix x.1.matrix c (view x b) Y cnt →
    cnt.area + (cnt.added+cnt.removed) ≤ 15000*x.1.rows*logFactor x.1.rows

variable (y : Trip F)

def Trip.incoming := transmit y.x y.u y.b
def Trip.sight := view y.x y.b
def Trip.t := y.sight.live.card
def Trip.setting : Settings :=
  ((y.x.1.rows,y.x.1.pairs),(y.u,y.t),y.b.1.1,fun _ => true)
def Trip.before := y.b.2
def Trip.frame := Feed.frame y.setting y.before
def Trip.start := Feed.refreshed y.setting y.before
def Trip.board := y.start.2.1.1
def Trip.opts := (y.u,y.t,true)
def Trip.costs := markedCost y.c y.sight.marks
def Trip.charged :=
  tab (0:ℤ) y.x.1.pairs (fun i => y.x.1.2.2 i - (if y.b.1.1 i then 4 else 0))
def Trip.array := fun i : Fin y.x.1.pairs => y.charged i.val
def Trip.ask := Forest.request y.x.1.rows y.x.1.pairs y.charged (tree y.x y.b) y.b.2.1.2
def Trip.job : Job F := (y.ask,y.board)
def Trip.issue : Routine F :=
  ((((y.job,y.start.2.1.2.1,y.start.2.1.2.2,y.start.1),y.start.2.2)),y.opts)
def Trip.branch := special y.x y.b
def Trip.distance := extent y.job
def Trip.interim := readTree y.x.1.rows (Branched.tree y.job)
def Trip.first : State F :=
  (y.start.1,(Window.destination y.issue,Window.arrival y.issue,y.start.2.1.2.2),
    (advanceAll y.issue.1).2)

end

/-! An empty pivot preserves the numerical state and every boundary label. -/
section
variable (y : Trip F)

theorem Trip.positive : 0 < y.u := y.scope.positive

theorem Trip.source :
    Current y.setting y.x.1.matrix y.costs y.sight.dual y.before := by
  have h : 14*height y.before+5 ≤ y.u^12 := y.good.room.row
  exact ⟨y.good.ready.valid,y.good.full,y.good.ordered,y.good.sums,by change 5*height y.before ≤ y.u^12;omega,le_rfl⟩

theorem Trip.ready :
    Current y.setting y.x.1.matrix y.costs y.sight.dual y.start :=
  (Feed.stationary y.source).1

theorem Trip.limits :
    height y.start ≤ height y.before ∧ width y.start ≤ width y.before :=
  (Feed.stationary y.source).2

theorem Trip.oriented :
    Restart.Oriented y.sight.chosen y.start.2.1.2.2 y.start.2.1.2.1 :=
  Guard.Labels.stationary (a:=y.setting) (s:=y.before) y.good.labels y.source

theorem Trip.source_room : Rescan.Room y.setting y.before y.N :=
  ⟨y.good.room.row,y.good.room.scale,y.good.room.span,y.good.room.page,y.good.room.main⟩

theorem Trip.live (i : Fin y.x.1.rows) : y.b.2.1.2 i.val = true ↔ i ∈ y.sight.live :=
  chosen_iff.symm

end

end

end NR53.Branched.Rescan.Outer
