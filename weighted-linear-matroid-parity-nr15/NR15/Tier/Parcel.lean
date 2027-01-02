import NR15.Tier.Screen
import NR15.Tier.Represented

/-! Local labels are exactly the flip sets owned by their stem. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Wedge NR53.Skew NR53.Phys NR53.Branched NR15.Root.Tags
open Finset Classical Matrix
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F} {n r p : ℕ}
  {S : Selection r} {τ : Reprice.Task (Ordinary.Name p S) n}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H} {m : Fin n → Prop}
  {k : Pillar R m} {o : Fin p → Pillar R m} {fee : Fin p → ℤ}
  {f : Axis x ↪ Fin n} {g : Fin (pairs x) ↪ Fin p} {price s : Fin n → ℤ}
  {Y : Matrix (Fin n) (Fin n) F} {W : Fin n → Fin n → F} {a : Alt Y}
  {raw : Pillar R m → Selection p → Channel F (Fin n)}

structure Parcel (x : Hand F) (τ : Reprice.Task (Ordinary.Name p S) n)
    (k : Pillar R m) (o : Fin p → Pillar R m) (fee : Fin p → ℤ)
    (f : Axis x ↪ Fin n) (g : Fin (pairs x) ↪ Fin p) : Prop where
  hit : ∀ i, i ∈ Set.range g ↔ o i = k
  axis : ∀ j, j ∈ Set.range f ↔ R.ofAxis j = k.val
  leg : ∀ i, f i = (layout τ).leg (g i.1,i.2)
  toll : ∀ i, fee (g i) = pairFee (selected x) (weight x) i

namespace Parcel
variable (d : Parcel x τ k o fee f g)
include d

theorem owner (V : Selection (pairs x)) : ∀ i ∈ V.map g, o i = k := by
  intro i t
  obtain ⟨j,_,h⟩ := mem_map.mp t
  exact (d.hit i).mp ⟨j,h⟩

theorem all (L : Selection p) (l : ∀ i ∈ L, o i = k) : ∃ V : Selection (pairs x), V.map g = L := by
  refine ⟨univ.filter fun i => g i ∈ L,?_⟩
  ext i
  constructor
  · intro t
    obtain ⟨j,e,rfl⟩ := mem_map.mp t
    exact (mem_filter.mp e).2
  intro t
  obtain ⟨j,rfl⟩ := (d.hit i).mpr (l i t)
  exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩

theorem span (q : Pure R m price s fee o raw) :
    Submodule.span F (Set.range (fun V : Selection (pairs x) => raw k (V.map g))) =
      Submodule.span F (virtuals R k.val) := by
  rw [← q.span]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨V,rfl⟩; exact ⟨_,rfl⟩
  rintro _ ⟨L,rfl⟩
  by_cases w : ∀ i ∈ L, o i = k
  · obtain ⟨V,rfl⟩ := d.all L w
    exact Submodule.subset_span ⟨V,rfl⟩
  push Not at w
  rw [q.outside k L w]
  exact Submodule.zero_mem _

theorem support {l : List (Fin n)} {V : Selection (pairs x)}
    (t : Origin.SourceWord τ (Sum.inl : Fin p → Ordinary.Name p S) (V.map g) l) :
    {i | i ∈ l} = f '' erased x V := by
  ext i
  change i ∈ l ↔ _
  rw [t.2,← from_leg,Layout.real]
  constructor
  · rintro ⟨i,u,b,rfl⟩
    obtain ⟨j,h,rfl⟩ := mem_map.mp u
    exact ⟨(j,b),h,d.leg _⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨g i.1,mem_map.mpr ⟨_,h,rfl⟩,i.2,d.leg i⟩

theorem screen (q : Pure R m price s fee o raw)
    (c : Origin.Captured R m price fee o raw τ a W) :
    Screen x (R.hub k.val) f price a W (fun V => raw k (V.map g)) := by
  refine ⟨(d.axis _).mpr (R.own _),by simpa using q.blank k,?_,?_,?_,?_⟩
  · intro V h
    exact q.wedge k _ (by simpa)
  · intro V i t
    have v := q.free k (V.map g) i t
    exact ⟨v.1,(d.axis _).mpr v.2⟩
  · intro i h
    have b := (d.axis (f i)).mp ⟨i,rfl⟩
    obtain t|⟨v,e⟩ := R.cover (f i)
    · exact (h (t.trans (congrArg R.hub b))).elim
    have w : R.tag v = k.val := (congrArg R.ofAxis e).trans b
    have r : Tree.spoke F (R.hub k.val) (NR53.Skew.axis F (f i)) = -bothEnds R v := by
      simp only [bothEnds,w,e]
      exact gen_swap _ _
    rw [d.span q,r]
    exact Submodule.neg_mem _ (Submodule.subset_span (.inr ⟨v,w,rfl⟩))
  intro V
  obtain ⟨l,t,b,h⟩ := c k (V.map g) (d.owner V)
  have eq : ∑ i ∈ V.map g, fee i = Deal.toll x V := by
    simp only [sum_map,d.toll,Deal.toll]
  rw [eq] at b h
  exact ⟨l,t.1,d.support t,b,h⟩

end Parcel
end NR15.Tier.Deal
