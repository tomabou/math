import NR15.Flag.VesselNear
import NR15.Flag.WarmRows
import NR15.Flag.WarmAligned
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

/-- Coupling between two corresponding cells, in the common physical
space of each epoch. The local coordinate map is used only for the ledger. -/
structure Coupled (x y : Cabinet F) (E : Pullback F N) (E' : Pullback F M)
    (σ : Fin N → Fin M) (π : (Fin N → F) →ₗ[F] (Fin M → F))
    (U : Chamber.Cell F N m) (U' : Chamber.Cell F M m') : Prop where
  axis : U'.pivot = σ U.pivot
  shift : U'.shift = U.shift
  packet : U'.packet = U.packet
  data : Cloned σ U.data U'.data
  inside : ∀ i ∈ Level.cell x U.level U.pivot, σ i ∈ Level.cell y U'.level U'.pivot
  physical : ∀ i ∈ Level.cell x U.level U.pivot,
    E' U'.level (U'.physical (σ i)) = π (E U.level (U.physical i))
  arms : ∀ i, (Chamber.node y E' U').arms i = π ((Chamber.node x E U).arms i)

theorem lookup_lifted (X : Packet) {n l : ℕ} (d : n = l)
    (T : Fin n → Fin N → F) (T' : Fin l → Fin M → F)
    (e : ∀ (i : Fin n) (j : Fin l), i.val = j.val → T' j = π (T i)) (k : ℕ) :
    Crossing.lookup X T' k = π (Crossing.lookup X T k) := by
  subst l
  rw [Crossing.lookup,Crossing.lookup]
  split
  · exact e _ _ rfl
  exact (map_zero π).symm

theorem Coupled.make
    (axis : U'.pivot = σ U.pivot) (shift : U'.shift = U.shift)
    (packet : U'.packet = U.packet) (data : Cloned σ U.data U'.data)
    (inside : ∀ i ∈ Level.cell x U.level U.pivot, σ i ∈ Level.cell y U'.level U'.pivot)
    (physical : ∀ i ∈ Level.cell x U.level U.pivot,
      E' U'.level (U'.physical (σ i)) = π (E U.level (U.physical i)))
    (arms : ∀ (i : Fin U.data.n) (j : Fin U'.data.n), i.val = j.val →
      E' U'.level (U'.value j) = π (E U.level (U.value i))) :
    Coupled x y E E' σ π U U' := by
  refine ⟨axis,shift,packet,data,inside,physical,?_⟩
  intro i
  change Crossing.lookup U'.packet (E' U'.level ∘ U'.value) i =
    π (Crossing.lookup U.packet (E U.level ∘ U.value) i)
  rw [packet]
  exact lookup_lifted _ data.width _ _ arms _

theorem near_given {j : ℕ}
    (same : Chamber.face U = Chamber.face V)
    (e : EqualIn ((Chamber.node x E U).fund j) (Chamber.node x E V)) : Near x E U V :=
  ⟨same,e.dom,e.rel,e.list,e.arms,rfl⟩

namespace Coupled
variable (v : Coupled x y E E' σ π U U')
include v

theorem value (old : Bundle.Stores U.data U.packet) (current : Bundle.Stores U'.data U'.packet)
    (i : Fin U.data.n) (j : Fin U'.data.n) (h : i.val = j.val) :
    E' U'.level (U'.value j) = π (E U.level (U.value i)) := by
  have g := v.arms (Bundle.name U.packet i.val)
  change Crossing.lookup U'.packet (E' U'.level ∘ U'.value) _ =
    π (Crossing.lookup U.packet (E U.level ∘ U.value) _) at g
  rw [Crossing.lookup_at old _ i,h,← v.packet,Crossing.lookup_at current _ j] at g
  exact g

theorem near (a : Near x E U V) (b : Near y E' U' V') :
    Coupled x y E E' σ π V V' := by
  have e : U.pivot = V.pivot := congrArg Pulse.Face.axis a.same
  have e' : U'.pivot = V'.pivot := congrArg Pulse.Face.axis b.same
  have w : U.shift = V.shift := congrArg Pulse.Face.shift a.same
  have w' : U'.shift = V'.shift := congrArg Pulse.Face.shift b.same
  have m : U.packet = V.packet := a.equal.list
  have m' : U'.packet = V'.packet := b.equal.list
  have u : U.data = V.data := congrArg Pulse.Face.data a.same
  have u' : U'.data = V'.data := congrArg Pulse.Face.data b.same
  have space : Level.cell x U.level U.pivot = Level.cell x V.level V.pivot := a.equal.dom
  have space' : Level.cell y U'.level U'.pivot = Level.cell y V'.level V'.pivot := b.equal.dom
  refine ⟨by rw [← e,← e',v.axis],by rw [← w,← w',v.shift],by rw [← m,← m',v.packet],
    by rw [← u,← u'];exact v.data,by rw [← space,← space'];exact v.inside,?_,?_⟩
  · intro i h
    have d : i ∈ Level.cell x U.level U.pivot := space.symm ▸ h
    have t := v.physical i d
    have l := (a.equal.rel.2 i d).2
    have k := (b.equal.rel.2 (σ i) (v.inside i d)).2
    exact k.symm.trans (t.trans (congrArg π l))
  intro i
  rw [← a.equal.arms,← b.equal.arms]
  exact v.arms i

end Coupled
end NR15.Flag.Aux.Vessel
