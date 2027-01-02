import NR15.Flag.CommonWindow
import NR15.Flag.CommonPass
import NR15.Root.MdFolioPayment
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

local notation "Y" => bunch g book side deck E

set_option maxHeartbeats 1800000 in
theorem travel
    (r : Conditions h n t b m) (fr : Fresh h.P h.d clocks)
    (sites : Ride.Sites t b K G φ)
    (name : chosen t.pairs b.1.1 = J)
    (v : RunAt h 1 clocks e A W P O D J S book side j g deck E b.2.2.2)
    (acc : Nested.account W P J S (O.due D) = Nested.account W P K S 0) :
    Ready h n t (Y) b m ∧
    Presented A K (Ride.tree t b) G φ (Ride.rates t b) b.1.2 e S (desk h n t (Y) b).2 m ∧
    ChartLanding e A W (Port.view t (run h n t (Y) b m).2.1).dual O D J S book side j h.rows
      h.N h.H h.a h.b (h.width 1) 0 (4*m) g.shape g.root g.chart (fun _ => False)
      (run h n t (Y) b m).1.1.1 (run h n t (Y) b m).2.1.2.2.2 := by
  obtain ⟨md,sz,dp⟩ := window r fr v
  have f : Cargo.Frame e A W P O D J S book side j h.rows
      h.N h.H h.a h.b (h.width 1) (0+4*m) g :=
    {v.work.live with margin := md}
  have wc : (fun i : Fin t.pairs => Ride.rates t b i.val) = W := Ride.charged t b K
  erw [← wc] at f acc ⊢
  obtain ⟨leave,seen,ln⟩ := departed_marked (L:=Ride.tree t b)
    (live:=b.1.2) (wv:=Ride.rates t b) (chosen:=b.1.1)
    f name v.tag r.space r.pos (Ride.masks (t:=t) (b:=b) (K:=K))
    sites.valid sites.forest sites.limits acc.symm sz dp r.scale r.narrow r.cap
  refine ⟨⟨(Stowed.ready f.ready).filed,leave⟩,seen,?_⟩
  dsimp only [Port.view,run,track,mix,ask,shiftBy,train,Stroke.after,prepared_job,Rail.arrival,
    NR53.Forest.request,Ride.tree,bunch,liveAt] at ln ⊢
  exact ln

end NR15.Stairs.Common

