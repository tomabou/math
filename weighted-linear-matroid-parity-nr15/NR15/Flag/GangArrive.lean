import NR15.Flag.GangWithdraw
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Gangway

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ}
  {h : Pitch} {N H a b M : ℕ} {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {L : Port.Book F} {u : Port.Data F} {E clocks : Mem ℕ} {deck : Deck F}
  {ι : Type*} {δ : ℝ} {T : ι → ℝ} {y : Bunch F}


variable [NeZero n]
  {g : Part F n} {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {side : EntryData F} {book : Binder F}
  {I : Type} [Fintype I] [DecidableEq I]
  {O : Parent F I n k (mates (Branched.layout e))}
  {D : I → Act F n}


open NR53.Snapshot

theorem arrive
    (v : Crew h (h.d+1) clocks e t.array.matrix (markedCost t.charge X.marks)
      X.dual X.chosen X.live y L.2.2.2)
    (sv : Port.view t L = X)
    (p : Snapshot.Prepared t.array.matrix t.charge X)
    (w : X.dual.Simple X.live) (dim : n = 2*(t.pairs+S₀.card))
    (ht : h.rows ≤ 2*t.rows) :
    Unloading n t.pairs h.N h.H h.a h.b y.1.1 ∧
      Port.Ready t X S₀ (endAt n t.pairs h.N h.H h.a y L) ∧
      Port.Ordered (endAt n t.pairs h.N h.H h.a y L) ∧
      Port.Monochrome (endAt n t.pairs h.N h.H h.a y L) := by
  obtain ⟨I,i₁,i₂,k,O,D,book,side,j,g,eq,v⟩ := v
  have r := withdraw v sv p w dim ht
  have sz := r.ready.ok.width
  unfold endAt
  rw [eq]
  refine ⟨r.unloading,r.delivered,?_,?_⟩
  · change NR15.Canopy.Sorted g.z.width g.chart
    rw [sz]
    exact v.work.live.sorted
  · refine ⟨h.rows,fun i _ => ?_⟩
    let j : Fin n := ⟨i.val,i.isLt.trans_eq sz⟩
    change g.z.board.2.1 j.val = rowBits n h.rows j
    exact (r.ready.ok.values.color j).trans (congrFun v.work.live.check j)

end NR15.Stairs.Gangway

