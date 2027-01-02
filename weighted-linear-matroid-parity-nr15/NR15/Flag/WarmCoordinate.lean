import NR15.Flag.WarmCoupled
import NR15.Flag.WarmExchange
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open Station.Menu Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N M m m' : ℕ}
    {x y : Cabinet F} {E : Pullback F N} {E' : Pullback F M}
    {σ : Fin N → Fin M} {π : (Fin N → F) →ₗ[F] (Fin M → F)}
    {U V : Chamber.Cell F N m} {U' V' : Chamber.Cell F M m'}

open Ridge
variable {p : Level.Sound N x} {q : Fold.Slot x} {z : Fold.Slot y}
    {s : Fin N → ℤ} {s' : Fin M → ℤ}
    {Y : Publication F N (Fin m)} {Y' : Publication F M (Fin m')}
    (ex : Exchange x y p q z E E' σ π)
    (start : Fold.top q ≤ U.level) (finish : Fold.top q + U'.level = Fold.top z + U.level)
    (region : ∀ i ∈ Level.cell x U.level U.pivot, i ∈ Fold.Body p q)
    (m₀ : Chamber.Live x Y s U)

/-- Coordinates of all vectors needed to continue a step without
consulting the ambient contact matrix. -/
structure Aligned (x : Cabinet F) (σ : Fin N → Fin M)
    (U : Chamber.Cell F N m) (U' : Chamber.Cell F M m') : Prop where
  physical : ∀ i ∈ Level.cell x U.level U.pivot, U'.physical (σ i) = send F σ (U.physical i)
  arms : ∀ (i : Fin U.data.n) (j : Fin U'.data.n), i.val = j.val →
      U'.value j = send F σ (U.value i)

include ex start finish region m₀

theorem Coupled.aligned (v : Coupled x y E E' σ π U U')
    (m₁ : Chamber.Live y Y' s' U') :
    Aligned x σ U U' := by
  constructor
  · intro i h
    exact (ex _ _ start finish (U.physical i)
      (fun j b => region _ ((m₀.physical _ h).inside _ b)) _).mp (v.physical i h)
  intro i j e
  exact (ex _ _ start finish (U.value i)
    (fun j b => region _ (m₀.under.loc i _ b)) _).mp (v.value m₀.stores m₁.stores i j e)

theorem Aligned.coupled (v : Aligned x σ U U')
    (pin : U'.pivot = σ U.pivot) (sh : U'.shift = U.shift)
    (pack : U'.packet = U.packet) (same : Cloned σ U.data U'.data)
    (inside : ∀ i ∈ Level.cell x U.level U.pivot, σ i ∈ Level.cell y U'.level U'.pivot) :
    Coupled x y E E' σ π U U' := by
  refine Coupled.make pin sh pack same inside ?_ ?_
  · intro i h
    exact (ex _ _ start finish (U.physical i)
      (fun j b => region _ ((m₀.physical _ h).inside _ b)) _).mpr (v.physical i h)
  intro i j e
  exact (ex _ _ start finish (U.value i)
    (fun j b => region _ (m₀.under.loc i _ b)) _).mpr (v.arms i j e)

end NR15.Flag.Aux.Vessel
