import NR15.Tier.MarketVector
/-! The position of a label reuses a physical address in its own
part. No data structure is needed for unrealized columns. -/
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

def slot (i : d.J) (y : d.Y α β i) := d.lift i (d.place α β i y)
def code (j : Σ i,d.Y α β i) := d.slot α β j.1 j.2

theorem slot_inj (i : d.J) : Function.Injective (d.slot α β i) :=
  (d.lift i).injective.comp (d.place α β i).injective

theorem slots (i : d.J) (k : Fin d.n) :
    k ∈ Set.range (d.slot α β i) ↔ d.R.ofAxis k = i.val := by
  refine Iff.trans ?_ ((d.part i).axis k)
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨j,rfl⟩
  exact ⟨(d.place α β i).symm j,congrArg (d.lift i) ((d.place α β i).apply_symm_apply j)⟩

theorem tag (i : d.J) (y : d.Y α β i) :
    d.R.ofAxis (d.slot α β i y) = i.val := (d.slots α β i _).mp ⟨_,rfl⟩

theorem code_inj : Function.Injective (d.code α β) := by
  rintro ⟨i,y⟩ ⟨j,t⟩ e
  change d.slot α β i y = d.slot α β j t at e
  have b : i = j := Subtype.ext (((d.tag α β i y).symm.trans (congrArg d.R.ofAxis e)).trans
    (d.tag α β j t))
  subst j
  rw [d.slot_inj α β i e]

theorem codes (j : Fin d.n) :
    j ∈ Set.range (d.code α β) ↔ d.R.ofAxis j ∈ others d.R d.f := by
  constructor
  · rintro ⟨⟨i,y⟩,rfl⟩
    change d.R.ofAxis (d.slot α β i y) ∈ _
    rw [d.tag]
    exact i.property
  intro m
  obtain ⟨y,r⟩ := (d.slots α β ⟨_,m⟩ j).mpr rfl
  exact ⟨⟨⟨_,m⟩,y⟩,r⟩

def sourceAt (k : Fin d.n) : Option (Σ i,d.Y α β i) :=
  if h : k ∈ Set.range (d.code α β) then some h.choose else none

theorem source_slot (i : d.J) (y : d.Y α β i) :
    d.sourceAt α β (d.slot α β i y) = some ⟨i,y⟩ := by
  have b : d.slot α β i y ∈ Set.range (d.code α β) := ⟨⟨i,y⟩,rfl⟩
  rw [sourceAt,dite_eq_left b,d.code_inj α β (show d.code α β b.choose = d.code α β ⟨i,y⟩ from b.choose_spec)]

theorem source_unit (k : Fin d.n) (m : d.R.ofAxis k ∉ others d.R d.f) :
    d.sourceAt α β k = none := by rw [sourceAt,dite_eq_right (mt (d.codes α β k).mp m)]

def entire (k : Fin d.n) : Fin d.n → F :=
  match d.sourceAt α β k with
  | none => axis F k
  | some ⟨i,y⟩ => d.v α β i y

theorem is_slot (i : d.J) (y : d.Y α β i) :
    d.entire α β (d.slot α β i y) = d.v α β i y := by rw [entire,d.source_slot]

theorem is_unit (k : Fin d.n) (m : d.R.ofAxis k ∉ others d.R d.f) :
    d.entire α β k = axis F k := by rw [entire,d.source_unit _ _ k m]

theorem within (j k : Fin d.n) (h : d.entire α β j k ≠ 0) :
    d.R.ofAxis k = d.R.ofAxis j := by
  by_cases e : d.R.ofAxis j ∈ others d.R d.f
  · obtain ⟨⟨i,y⟩,rfl⟩ := (d.codes α β j).mpr e
    change d.R.ofAxis k = d.R.ofAxis (d.slot α β i y)
    change d.entire α β (d.slot α β i y) _ ≠ _ at h
    rw [d.is_slot] at h
    rw [d.tag]
    exact by_contra fun a => h (d.lift_zero α β _ _ k a)
  rw [d.is_unit α β _ e] at h
  by_cases b : k = j
  · rw [b]
  exact (h (by simp [axis,b])).elim

end Desk
end NR15.Tier.Market
