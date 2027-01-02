import NR15.Tier.MixNodes
/-! One physical address for each live unit, pivot, or nonempty
candidate. The physical address chosen for a small-star pivot
can differ from the original pivot address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)


abbrev Plain := b.a.d.Plain α β
abbrev present := Port.present b.a.d.singles (b.o α β)
abbrev matrix := Tags.table (warehouse b.a.d.x) (b.vector α β)
abbrev vectors := NR15.Root.Board.vectors (fun i => axis F (pivot i)) (b.vector α β)

def ref (u : b.Plain α β) : Fin b.n :=
  Sum.elim (Sum.elim id (fun i => b.a.d.slot α β i (b.o α β i)))
    (fun j => b.a.d.slot α β j.1 j.2) u

def plainAt (k : Fin b.n) : b.Plain α β :=
  match b.a.d.sourceAt α β k with
  | none => .inl (.inl k)
  | some ⟨i,y⟩ => if b.o α β i = y then .inl (.inr i) else .inr ⟨i,y⟩


theorem back (u : b.Plain α β) (h : b.present α β u) :
    b.ref α β u ∈ b.a.d.domain ∧ b.plainAt α β (b.ref α β u) = u := by
  rcases u with ((k|i)|⟨i,y⟩)
  · refine ⟨Or.inl h,?_⟩
    change b.plainAt α β k = _
    rw [plainAt,b.a.d.source_unit α β k (b.a.d.private_axis k h)]
  · refine ⟨b.a.d.slot_in α β _ _,?_⟩
    change b.plainAt α β (b.a.d.slot α β i (b.o α β i)) = _
    rw [plainAt,b.a.d.source_slot]
    simp
  refine ⟨b.a.d.slot_in α β _ _,?_⟩
  change b.plainAt α β (b.a.d.slot α β i y) = _
  rw [plainAt,b.a.d.source_slot]
  exact ite_eq_right (show b.o α β i ≠ y from h)

theorem forth (k : Fin b.n) (h : k ∈ b.a.d.domain) :
    b.present α β (b.plainAt α β k) ∧ b.ref α β (b.plainAt α β k) = k := by
  rcases h with t|t
  · rw [plainAt,b.a.d.source_unit α β k (b.a.d.private_axis k t)]
    exact ⟨t,rfl⟩
  obtain ⟨⟨i,y⟩,rfl⟩ := (b.a.d.codes α β k).mpr t
  change b.present α β (b.plainAt α β (b.a.d.slot α β i y)) ∧
    b.ref α β (b.plainAt α β (b.a.d.slot α β i y)) = _
  rw [plainAt,b.a.d.source_slot]
  dsimp only
  split
  next e => subst y; exact ⟨trivial,rfl⟩
  next e => exact ⟨e,rfl⟩

theorem ref_bij : Set.BijOn (b.ref α β) {u | b.present α β u} b.a.d.domain := by
  refine ⟨fun u e => (b.back α β u e).1,?_,?_⟩
  · intro u a v c t
    exact ((b.back α β u a).2.symm.trans (congrArg (b.plainAt α β) t)).trans
      (b.back α β v c).2
  intro j t
  exact ⟨_,b.forth α β j t⟩


end Hybrid
end NR15.Tier.Market

