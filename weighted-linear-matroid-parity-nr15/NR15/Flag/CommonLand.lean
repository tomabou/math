import NR15.Flag.CommonWindow
import NR15.Blank.Timed
import NR15.Split.Masked
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Common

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

open NR53.Forest NR53.Phase NR15.Flag.StaticCost NR15.Run
open NR53.Snapshot NR53.Substitute.Pool NR15.Boundary
variable {F : Type} [Field F] [DecidableEq F] {n k m j : ℕ}
  {h : Pitch} {t : Stage F} {b : Port.Book F} {y : Bunch F}
  {J K : Selection t.pairs} {S₀ : Selection t.rows}
  {G : Locations t.rows (Ride.tree t b).1 (NR53.Forest.count (Ride.tree t b)+1)}
  {φ : Fin (NR53.Forest.count (Ride.tree t b)+1) → ℕ} 
  {clocks : Mem ℕ} {ι : Type*} {δ : ℝ}


variable [NeZero n]
  {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {side : EntryData F} {book : Binder F} {g : Part F n}
  {I : Type} [Fintype I] [DecidableEq I]
  {O : Parent F I n k (mates (Branched.layout e))}
  {D : I → Act F n} {deck : Deck F} {E : Mem ℕ}
local notation "S" => Snapshot.live (Ride.shadow t b K)
local notation "P" => Snapshot.dual (Ride.shadow t b K)
local notation "W" => markedCost t.charge (Snapshot.marks (Ride.shadow t b K))
local notation "A" => t.array.matrix

variable {d' : Prices t.rows t.a.2.2.2.1} {x : Scroller F} {marks : Chart.Marks F}

set_option maxHeartbeats 1200000 in
theorem land (r : Conditions h n t b m)
    (v : RunAt h 1 clocks e A W P O D J S book side j g deck E b.2.2.2)
    (acc : Nested.account W P J S (O.due D) = Nested.account W P K S 0)
    (z : ChartLanding e A W d' O D J S book side j h.rows h.N h.H h.a h.b (h.width 1)
      0 (4*m) g.shape g.root g.chart (fun _ => False) x marks) :
    Settled h 1 (revise h.d 0 1 clocks) e A W d' J S ((x,book,side),deck,E)
      marks (Nested.account W d' K S 0) := by
  obtain ⟨f,eq,fr,_,hidden,_,_,clock,save⟩ := z
  have c := v.work.live
  have t₀ : Travel h (Equiv.refl _) g f 0 (2*(4*m)) := by
    unfold Travel
    rw [fr.check,c.check]
    exact Clocked.cross clock c.ready.ok.tape.clean.build.separate
      (owners c.config.stock.2.1 fr.config.stock.2.1) (fun _ h => h.elim)
  have w := v.work.chain.priced t₀ (debit r)
  have tag : Tag e A J S O D f marks := by
    refine ⟨?_,save⟩
    intro l q
    rw [hidden] at q
    rw [fr.check,← c.check]
    exact v.tag.face l q
  have u : RunAt h 1 (revise h.d 0 1 clocks) e A W d' O D J S book side j f deck E marks :=
    ⟨⟨fr,w,v.work.safe⟩,tag,v.inner.keep hidden (fun _ _ => Iff.rfl)⟩
  rw [← eq]
  exact u.settled (transfer acc)

end NR15.Stairs.Common

