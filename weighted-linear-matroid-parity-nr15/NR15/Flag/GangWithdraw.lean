import NR15.Flag.GangFrame
import NR15.Stairs.Adjust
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

theorem withdraw
    (v : RunAt h (h.d+1) clocks e t.array.matrix (markedCost t.charge X.marks)
      X.dual O D X.chosen X.live book side j g deck E L.2.2.2)
    (sv : Port.view t L = X)
    (p : Snapshot.Prepared t.array.matrix t.charge X)
    (w : X.dual.Simple X.live) (dim : n = 2*(t.pairs+S₀.card))
    (ht : h.rows ≤ 2*t.rows) :
    Withdraw t X S₀ e g side L h.N h.H h.a h.b := by
  have r := v.work.live
  have z := v.work.chain.bare (by omega)
  have en := z.clear r.config.stock
  have fee : O.charge g.shape g.fees = g.fees := by
    funext i
    exact blend_ordinary (en i)
  have sc := r.config.history
  rw [z.op,fee] at sc
  have rec₀ := v.tag.saved r.config.legs.sub
  rw [z.op] at rec₀
  have d := r.ready
  rw [top_width] at d
  exact ⟨d,r.given,r.config.legs,en,sc,
    (Capture.saved_iff (same_board (x:=g.z.1.1) d.ok.values)).mp rec₀,
    sv,p,w,fun i => v.tag.face i (en _),(small r.check).trans ht,dim⟩

end NR15.Stairs.Gangway

