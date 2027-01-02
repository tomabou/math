import NR15.Root.HiAtlas
import NR15.Root.HighMeasure

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f
local notation "U" => Prod.fst f
open NR53.Phys.Bands
variable {φ : Set (Fin n) → ℕ}

def massAt (φ : Set (Fin n) → ℕ) (f : Replace.Packet F) (i : Fin n) :=
  ∑ k ∈ range f.1, if i ∈ Old.area n f k then (f.2.1.2 k).2.2.2.1.toNat * φ (Old.area n f k) else 0

theorem tm (h : k+1+l = p.2.1) (m : ℕ) : (shaft p m k).2.1 = Ridge.duration p l := by
  simp only [shaft]
  cases l with
  | zero =>
    rw [ite_eq_left (by omega)]
    rfl
  | succ l =>
    rw [ite_eq_right (by omega),Ridge.duration,Ridge.cell,show p.2.1-(l+1)=k+1 by omega]

namespace Catalog
variable (c : Catalog n x f) (y₀ : Level.Sound n x)
include c y₀

theorem bill (h : k < U) (m : i ∈ P k) :
    Meter.bill φ (Ridge.deck n x) i (above f i U k) =
    (f.2.1.2 k).2.2.2.1.toNat * φ (P k) := by
  obtain ⟨j,r,v⟩ := c.marked.named _ h
  have a := c.group y₀.own y₀.order h m v
  have w : i ∈ Level.cell x (above f i U k) j := a ▸ m
  have q : (f.2.1.2 k).2.2.2.1.toNat = Ridge.duration (x.2 i.val) (above f i U k) :=
    (congrArg (fun v : Entry F => v.2.1) (c.value h m)).trans (tm ((up m h).trans (c.height i)) _)
  rw [Meter.bill,zone_eq y₀ w,← a,q]
  rfl

theorem mass (i : Fin n) :
    massAt φ f i = Meter.value φ (Ridge.deck n x) i := by
  rw [massAt,← sum_filter,Meter.value]
  apply sum_bij (fun k _ => above f i U k)
  · intro k e
    obtain ⟨h,m⟩ := mem_filter.mp e
    exact mem_range.mpr (c.bound (mem_range.mp h) m)
  · intro k e l t v
    obtain ⟨h,m⟩ := mem_filter.mp e
    obtain ⟨w,z⟩ := mem_filter.mp t
    have := up m (mem_range.mp h)
    have := up z (mem_range.mp w)
    exact unique m z (by omega)
  · intro l e
    obtain ⟨k,h,m,q⟩ := c.row i (mem_range.mp e)
    exact ⟨k,mem_filter.mpr ⟨mem_range.mpr h,m⟩,q⟩
  intro k e
  obtain ⟨h,m⟩ := mem_filter.mp e
  exact (c.bill y₀ (mem_range.mp h) m).symm

end Catalog
end Logbook
end NR15.Root.High
