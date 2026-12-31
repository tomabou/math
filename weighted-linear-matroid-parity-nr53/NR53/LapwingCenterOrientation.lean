import NR53.LapwingCenterScale
import NR53.LapwingTintReturn

/-! Updating the prices at a visible change uses exactly the side bits of the old tableau. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Center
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
variable {mark : Mem Bool} {ℓ : I → Mem Bool}
  {z₀ : I → Data F}
variable {M₀ : I → ℕ}

theorem Enter.labels_updated (q : Enter a s mark N A c L)
    (m : Restart.Oriented (selected a s) s.2.1.2.2 s.2.1.2.1)
    (solver : Sparse.Input F → Sparse.Stage F) :
    let y := updated solver a s mark
    Restart.Oriented (selected a s) y.2.1.2.2 y.2.1.2.1 := by
  have : NeZero s.2.1.1.1.1.1.1.1 := q.positive
  exact Middle.repost_keeps q.full q.ordered q.sums q.obs q.seen m solver

end NR53.Branched.Rescan.Renew.Center
