import NR15.Tier.MarketRoute

/-! Bijection to the plain dictionary domain. The blank slot of
each part is used for its mandatory stem. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)


abbrev Plain := NR15.Root.Board.Plain (Fin d.n) (d.Y α β)
abbrev o := (d.candidates α β).choose
abbrev rank := levels (d.labels α β)
abbrev present := NR15.Root.Port.present d.singles (d.o α β)
abbrev matrix := NR15.Root.Tags.table (warehouse d.x) (d.v α β)
abbrev vectors := NR15.Root.Board.vectors (fun i => axis F (pivot i)) (d.v α β)

theorem label_blank (i : d.J) (y : d.Y α β i) :
    d.labels α β i y = ∅ ↔ d.o α β i = y := by
  have a := (d.candidates α β).choose_spec
  obtain ⟨k,t⟩ := d.deployed.pure.blanks (d.tiers α β) i
  exact ⟨fun h => (a.real _ _ h).symm,fun e => by
    have w : k = y := (a.real _ _ t).trans e
    exact w ▸ t⟩

def ref (u : d.Plain α β) : Fin d.n :=
  Sum.elim (Sum.elim id (fun i => d.slot α β i (d.o α β i)))
    (fun j => d.slot α β j.1 j.2) u

def plainAt (k : Fin d.n) : d.Plain α β :=
  match d.sourceAt α β k with
  | none => .inl (.inl k)
  | some ⟨i,y⟩ => if d.o α β i = y then .inl (.inr i) else .inr ⟨i,y⟩

def idAt (u : d.Plain α β) := d.loc α β (d.ref α β u)
def color (u : d.Plain α β) := d.ink α β (d.ref α β u)

theorem back (u : d.Plain α β) (h : d.present α β u) :
    d.ref α β u ∈ d.domain ∧ d.plainAt α β (d.ref α β u) = u := by
  rcases u with ((k|i)|⟨i,y⟩)
  · refine ⟨Or.inl h,?_⟩
    change d.plainAt α β k = _
    rw [plainAt,d.source_unit α β k (d.private_axis k h)]
  · refine ⟨d.slot_in α β _ _,?_⟩
    change d.plainAt α β (d.slot α β i (d.o α β i)) = _
    rw [plainAt,d.source_slot]
    simp
  refine ⟨d.slot_in α β _ _,?_⟩
  change d.plainAt α β (d.slot α β i y) = _
  rw [plainAt,d.source_slot]
  exact ite_eq_right (show d.o α β i ≠ y from h)

theorem forth (k : Fin d.n) (h : k ∈ d.domain) :
    d.present α β (d.plainAt α β k) ∧ d.ref α β (d.plainAt α β k) = k := by
  rcases h with t|t
  · rw [plainAt,d.source_unit α β k (d.private_axis k t)]
    exact ⟨t,rfl⟩
  obtain ⟨⟨i,y⟩,rfl⟩ := (d.codes α β k).mpr t
  change d.present α β (d.plainAt α β (d.slot α β i y)) ∧
    d.ref α β (d.plainAt α β (d.slot α β i y)) = _
  rw [plainAt,d.source_slot]
  dsimp only
  split
  next e => subst y; exact ⟨trivial,rfl⟩
  next e => exact ⟨e,rfl⟩

theorem ref_bij : Set.BijOn (d.ref α β) {u | d.present α β u} d.domain := by
  refine ⟨fun u e => (d.back α β u e).1,?_,?_⟩
  · intro u a v b t
    exact ((d.back α β u a).2.symm.trans (congrArg (d.plainAt α β) t)).trans
      (d.back α β v b).2
  intro j t
  exact ⟨_,d.forth α β j t⟩

theorem id_bij : Set.BijOn (d.idAt α β) {u | d.present α β u} {i | i < d.size α β} :=
  (d.mapped α β).comp (d.ref_bij α β)

theorem realize (u : d.Plain α β) (h : d.present α β u) :
    d.entire α β (d.ref α β u) = d.vectors α β u := by
  rcases u with ((k|i)|⟨i,y⟩)
  · exact d.is_unit α β k (d.private_axis k h)
  · exact (d.is_slot α β _ _).trans
      (d.empty_vector α β i _ ((d.label_blank α β _ _).mpr rfl))
  exact d.is_slot α β i y

theorem color_bij (u : d.Plain α β) (h : d.present α β u) :
    d.idAt α β u < d.black α β ↔ d.color α β u = true :=
  (d.numbered α β _ ((d.back α β u h).1)).2.2

end Desk
end NR15.Tier.Market
