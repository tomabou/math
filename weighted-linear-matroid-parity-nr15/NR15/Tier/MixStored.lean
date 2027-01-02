import NR15.Tier.MixTone
import NR15.Tier.MixMass
import NR15.Tier.MixDecode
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
variable (d : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)


def CorrectRows (G : Grid F) := ∀ i j, d.present α β i → d.present α β j →
  d.idAt α β i < d.black α β → G (d.idAt α β i) (d.idAt α β j) = d.matrix α β i j

theorem metadata (u : d.Plain α β) (h : d.present α β u) :
    (Gallery.metadata (d.gallery α β)).1 (d.idAt α β u) = Port.sort u ∧
    (Gallery.metadata (d.gallery α β)).2.1 (d.idAt α β u) = d.idAt α β (Port.stem u) ∧
    (Gallery.metadata (d.gallery α β)).2.2 (d.idAt α β u) = Port.price (d.rank α β) u := by
  have t : d.idAt α β u < Gallery.n (d.gallery α β) := (d.id_bij α β).mapsTo h
  have v : Gallery.src (d.gallery α β) (d.idAt α β u) = (d.ref α β u).val :=
    d.reverse_id α β u h
  simp only [Gallery.metadata,tab_in _ _ t,v]
  exact ⟨d.role α β u h,d.owning α β u h,d.grade α β u h⟩

theorem stored {G : Grid F} (e : d.CorrectRows α β G) :
    Port.Stored (d.matrix α β) d.a.d.singles (d.o α β) (d.rank α β) (d.ink α β) (d.idAt α β)
      (Gallery.view (d.gallery α β) G) := by
  refine ⟨d.room α β,d.id_bij α β,fun u h => (d.metadata α β u h).1,
    fun u h => (d.metadata α β u h).2.1,fun u h => (d.metadata α β u h).2.2,d.ink_bij α β,?_⟩
  intro i t j u
  change (if d.idAt α β i < d.black α β then G _ _ else
    if d.idAt α β j < d.black α β then 0 - G _ _ else 0) = _
  split
  next h => exact e i j t u h
  next a =>
    split
    next h =>
      rw [zero_sub,e j i u t h]
      exact (congrFun (congrFun (d.alt α β).transpose j) i).symm
    next b =>
      symm
      by_contra y
      have w := d.graded α β i j y
      have x := Bool.eq_false_iff.mpr (mt (d.ink_bij α β i t).mpr a)
      have z := Bool.eq_false_iff.mpr (mt (d.ink_bij α β j u).mpr b)
      simp [x,z] at w

end Hybrid
end NR15.Tier.Market

