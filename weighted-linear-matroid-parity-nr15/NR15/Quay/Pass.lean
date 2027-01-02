import NR15.Quay.Film
import NR15.Quay.Fees
import NR15.Root.HiPassport
import NR15.Delta.Common
import NR15.Boat.Seal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay



open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}

open NR15.Boat NR15.Root.High.Logbook
variable {q : Run x} {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}


open NR15.Shore NR15.Tangent
set_option maxHeartbeats 1800000
set_option quotPrecheck false
open NR53.Phys.Bands NR53.Wedge.Spin NR15.Canopy NR53.Branched.Refill
namespace Return
variable (a : Return δ k x)
local notation "w" => wide₁ x


theorem previous (x : Attempt F c) :
    Passport (wide₀ x) (t₁ x).rows (t₁ x).pairs (warehouse (s₁ x)) (board₀ x) (book₀ x) :=
  passport x.v.marked.stored.full x.v.marked.stored.ordered rfl x.v.marked.sums
    x.valid.clean x.valid.tips

theorem current :
    Passport (w) (t₁ x).rows (t₁ x).pairs a.hub a.frame.1.2.2.1.2.1 a.frame.1.2.2.1.2.2 := by
  have u : Pinned (Digit.width a.frame) a.hub a.frame.1.2.2.1.2.2 := a.tip
  have v : Rescan.Period.Bound.Broad (Digit.width a.frame) a.tree := a.clean
  rw [a.after.1] at u v
  exact passport a.stored.full a.stored.ordered a.after.1 a.complete.2.2.1 v u

theorem zero {i : Fin (w)} (d : i ∈ a.keepers) : a.blank i.val = 0 :=
  Boat.clear a.first a.ready a.posted.valid i d

theorem old_fee {i : Fin (w)} (d : i ∈ a.keepers) :
    leafPrice (w) a.tree i = leafValues (w) a.board.1 i :=
  ((a.current.prices i).symm.trans ((a.ready.rates (c₁:=a.board.2.2.1)).2.2.2 i (a.zero d)))

end Return

theorem Proof.fee (pf : Proof a key fare) {i : Fin (wide₁ x)}
    (q : 2 ≤ key i.val) (d : i ∈ a.keepers) :
    leafValues (wide₁ x) a.q.out.1 i = leafPrice (wide₁ x) a.tree i := by
  obtain ⟨L,e,s⟩ := pf.course
  have m : 0 < key i.val := lt_of_lt_of_le (by decide) q
  have y := e.save (i:=i) (m.trans_eq (s i))
  rw [a.q.landing_leaf,←a.r.receipt.leaf] at y
  exact y.symm.trans ((safe_price a.r.receipt pf.registry a.q.origin.wide q).symm.trans
    (a.old_fee d).symm)

namespace Return

end Return
end NR15.Bay
