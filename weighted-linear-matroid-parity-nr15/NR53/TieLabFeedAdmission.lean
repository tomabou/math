import NR53.TieLabFeedShelf

/-! Begin with the correct visibility test and the same sets of real pairs and live units. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Feed
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n N : ℕ}
open Repair.Actual Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
  {E : ℕ} {z : Data F}
open Restart Refill Postorder.Split Contacts.Remap Restitch
variable {T : I → ℝ} {Q : I → ℕ} {m : I → Sheet F} {b : I → Raise.Done F}
  {x : I → Data F} {Y : Sheet F} {out : Raise.Done F}
open Phys.Reader
variable {M : ℕ}

theorem reenter (q : Current a A w L s) (r : Rescan.Room a s N) :
    InView (survey F) (small a (refreshed a s)) (refreshed a s) N A w L :=
  at_start (stationary q).1 (refreshed_room q r) (refreshed_light q r) (refreshed_depth q r)

theorem from_current (q : Current a A w L s) (r : Rescan.Room a s N)
    (v : Rescan.Light s N) (d : DepthFit s N) (l : N ≤ M) (b : 165 ≤ M) :
    Shelf (refreshed a s).2 a.2.1.1 M (firstMap a s) :=
  shelf_sheet q.full q.ordered q.sums (same_mask a s) (Tight.refl q.valid.basis)
    (previous (a:=small a s) (at_start q r v d) l b)

end NR53.Branched.Rescan.Renew.Feed
