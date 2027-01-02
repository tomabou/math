import NR15.Flag.WarmCoordinate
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


variable {p' : Level.Sound M y} {w : Log} {hit : Set (Fin N)}
  (g₀ : Growing N x 0) (a₀ : Retained x y w σ hit)
  (t : Ridge.Lift p p' w σ q z)

structure Relayed (x y : Cabinet F)
    (E : Pullback F N) (E' : Pullback F M)
    (σ : Fin N → Fin M) (π : (Fin N → F) →ₗ[F] (Fin M → F))
    (U : Chamber.Cell F N m) (U' : Chamber.Cell F M m') : Prop where
  limit : U'.limit = U.limit
  ready : U'.shift = U.shift → Coupled x y E E' σ π U U'

include ex m₀ g₀ a₀ t
theorem Aligned.at_bottom (a : Aligned x σ U U')
    (p₀ : U.pivot = Fold.hub p q) (p₁ : U'.pivot = Fold.hub p' z)
    (g : U.level = Fold.bot q) (g' : U'.level = Fold.bot z)
    (pack : U'.packet = U.packet) (same : Cloned σ U.data U'.data)
    (lim : U'.limit = U.limit) :
    Relayed x y E E' σ π U U' := by
  have reg : ∀ i ∈ Level.cell x U.level U.pivot, i ∈ Fold.Body p q := by
    rw [g,p₀]
    exact fun i h => Fold.shrink p q (Fold.in_core.mpr h)
  refine ⟨lim,fun sh => Aligned.coupled ex (g.symm ▸ Fold.depth p q)
    (by rw [g,g'];exact t.length p p') reg m₀ a (by rw [p₁,p₀,t.pin])
    sh pack same ?_⟩
  rw [g,g',p₀,p₁]
  intro i h
  apply Fold.in_core.mp
  rw [← t.core p p' g₀ a₀]
  exact mem_image_of_mem _ (Fold.in_core.mpr h)

end NR15.Flag.Aux.Vessel
