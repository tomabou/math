import NR15.Domino.Table
import NR15.Contact.Space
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

namespace OriginMap
variable (z : OriginMap a.q)
theorem limits {Z : ℕ → Fin (wide₀ x) → F} {π : Aux.Table F}
    (g : Aux.Stored (raw₀ x) (rank₀ x) Z π) (y : Aux.Supported π Z z.held)
    (v : 2 * (rank₀ x + Aux.height π) ≤ H*H) (i : 0 < H) (r : H + 4*x.count ≤ G) :
    Contact.Limits (Bay.entry x) π H G := by
  have j := x.v.marked.permitted x.correct
  refine Contact.space (Renew.masks (t₁ x) (reply x)) j.initial.full
    (Mast.original j x.valid.clean) j.changes g v i (t₁ x).bounds.2.2.2.1
    ?_ ((Nat.add_le_add_left (Pier.count x.v.marked x.correct) _).trans r) ?_
  · have t := (t₁ x).bounds.1
    unfold Digit.Stage.rows Digit.Stage.pairs
    omega
  · intro w b
    cases Contact.namesUnique z.id b
    exact y
end OriginMap


end NR15.Bay
