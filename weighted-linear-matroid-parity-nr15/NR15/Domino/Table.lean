import NR15.Domino.Origin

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

def send (x : Attempt F c) (w : Boat.Bundle F) (π : Aux.Table F) :=
  Boat.dispatch w (Contact.out (Bay.entry x) π)

namespace OriginMap
variable (z : OriginMap a.q)
abbrev transfer := (Boat.relocate a.q.G a.shift).comp (Contact.restrict F z.e)
abbrev hit := z.old.domain (flips x) (live x)
abbrev held := Set.range z.old.leg \ z.hit

theorem table (p : Proof a key fare) {Z : ℕ → Fin (wide₀ x) → F} {π : Aux.Table F}
    (g : Aux.Stored (raw₀ x) (rank₀ x) Z π) (y : Aux.Supported π Z z.held) :
    Aux.Updated a.raw (rank₁ x) z.transfer Z π (send x a.cargo π) := by
  have m := z.map.table Z π g y
  have v := z.map.support y m.1
  have b := p.double.deliver m.2 v
  exact ⟨b.1.trans m.1,b.2⟩

theorem unit {i : Fin (wide₁ x)} (p : Proof a key fare)
    (w : a.q.G i = Skew.axis F i) (v : a.shift i = Skew.axis F i) :
    z.transfer (Skew.axis F (z.e i)) = Skew.axis F i := by
  rw [transfer,LinearMap.comp_apply,Contact.restrict_axis]
  exact p.double.fix w v
end OriginMap


end NR15.Bay
