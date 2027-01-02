import NR53.InitLabPeriodKinAccept
import NR53.LapwingDeskEntry
import NR53.KiteLocal
import NR53.LapwingFreightLaunch

/-! Positive dimension and a common numerical search budget at a quiet entry. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open Wedge Wedge.Spin Spin.Deferred
open scoped Classical symmDiff
open Renew
namespace Quiet
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {i : Call F} {s : Frame i} {a : Visit F}
  {δ : ℝ} {k : ℕ} {e : Stock.Engine F k δ}

def ambient (a : Visit F) := width a.2.val.clean

instance occupied (a : Visit F) : NeZero (ambient a) := by
  let s := a.2.val
  have c := a.2.property
  obtain ⟨j,y⟩ := c.position
  have l : Rescan.live s.setting s.clean = s.snap.live := c.active
  have b : (Rescan.live s.setting s.clean).Nonempty := by rw [l]; exact card_pos.mp y.positive
  obtain ⟨_,_,_,_,_,_,_,_,_,ι,_⟩ := Projection.chart c.clean_now
  obtain ⟨t,r⟩ := b
  exact ⟨ne_of_gt (Nat.zero_lt_of_lt (ι ⟨t,r⟩).isLt)⟩

theorem permit (s : Frame i) (d : 0 < δ) :
    Kin.CanRun i.x.1.matrix (Rescan.visible s.setting) (Projection.params s.setting) δ := by
  have shown : Rescan.visible s.setting = univ := by
    ext j
    exact iff_of_true (chosen_iff.mpr rfl) (mem_univ _)
  exact Projection.can_run (a:=s.setting) i.mid.scope.starts.full shown
    (Nat.pow_le_pow_right i.mid.scope.positive (by decide : 5 ≤ 8)) le_rfl (subtreeEstimate d)

def factor (k : ℕ) (δ : ℝ) := max (12*k) ⌈2*Recovery.constantFor δ⌉₊

theorem enough (k : ℕ) (δ : ℝ) :
    2*Recovery.constantFor δ ≤ factor k δ :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

/-! Retain the opening geometry and the last certified request of one charged inner period. -/
abbrev Archive (a : Visit F) :=
  Ledger.Atlas F (Projection.Pivots a.2.val.setting a.2.val.clean) (ambient a)
    a.1.x.1.rows a.1.x.1.pairs

abbrev Node (a : Visit F) (o : Archive a) (k : ℕ) (δ : ℝ) :=
  Kin o a.1.x.1.matrix a.1.c (Rescan.marked a.2.val.setting) (Rescan.visible a.2.val.setting)
    (Projection.params a.2.val.setting) δ k (factor k δ) (200*a.1.N) a.1.N
    (a.1.u^12) (smallLimit a.2.val.setting) a.1.x.2.1

structure Job (a : Visit F) (e : Stock.Engine F k δ) where
  o : Archive a
  x : Node a o k δ
  y : Node a o k δ
  B : ℝ
  J : Selection a.1.x.1.pairs
  backing : Ledger.Backing o (cabinet a.2.val.clean) a.2.val.clean.2.1.2.1.1
    a.2.val.clean.2.1.2.2 a.2.val.clean.2.2 (height a.2.val.clean)
    (a.1.u^2) (a.1.u^4) a.1.u a.1.N
  costs : o.costs = Phys.leafPrice (width a.2.val.clean) (cabinet a.2.val.clean)
  ready : Kit.Ready x.turn.kit (a.1.u^2) a.1.N
  turn : x.turn = Shipment.beginTurn a.2.val.setting a.2.val.clean a.2.val.sheet
  motor : x.motor = a.2.val.motor
  first : x.before = a.2.val.snap
  zero : x.turn.kit.tick = 0
  screen : Rescan.visible a.2.val.masked = Rescan.visible a.2.val.setting ∩ o.visible
  trip : x.Trip y e B
  cert : y.Certified e J

/-! The saved stacks retain all the original prefix sums. -/
theorem Job.sums (_j : Job a e) (i : Fin (width a.2.val.clean)) :
    Front.Pile.Sums i.val ((cabinet a.2.val.clean).2 i.val) :=
  a.2.property.toCoherent.clean_now.sums _ i.isLt

end Quiet

end NR53.Branched.Rescan.Outer.MiddleRun
