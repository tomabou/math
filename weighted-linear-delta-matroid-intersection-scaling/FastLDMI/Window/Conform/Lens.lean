import FastLDMI.Tier.Clipped
import FastLDMI.Tier.Guard

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Tier
noncomputable section
namespace Conform
variable {V U K : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] [Field K]
  {i j h k : V} {a b : U} {l t : ℤ} {p q r : V → ℤ} {f g : V → K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {C D : V → Prop} {m d : V → V} {e : U → V} {x y : Store V K}

/-- A saved lower table is required only on its own component. -/
structure Lens (C : V → Prop) (x y : Store V K) : Prop where
  names : ∀ i, C i → y.m i = x.m i
  price : ∀ i, C i → y.q i = x.q i
  node : ∀ i, C i → y.nodes i = x.nodes i
  cells : ∀ i j, C i → C j → y.B i j = x.B i j

namespace Lens
variable (v : Lens C x y)
include v

omit [DecidableEq V] [Fintype V] [Field K] in
theorem symm : Lens C y x :=
  ⟨fun _ p => (v.names _ p).symm,fun _ p => (v.price _ p).symm,fun _ p => (v.node _ p).symm,
    fun _ _ p q => (v.cells _ _ p q).symm⟩

omit [DecidableEq V] [Fintype V] [Field K] in
theorem area (p : C i) : Arbor.region C y.m (y.m i) = Arbor.region C x.m (x.m i) := by
  ext j; unfold Arbor.region
  exact and_congr_right fun q => by rw [v.names _ p,v.names _ q]

omit [Fintype V] in
theorem cache (q : Tier.Cache P Y C x M) : Tier.Cache P Y C y M := by
  have f (i : V) (p : C i) :
      Tier.Stored P Y (Arbor.region C y.m (y.m i)) (y.m i) y.q M (y.nodes (y.m i)) := by
    rw [v.names _ p,v.node _ (q.internal p)]
    apply (q.stored i p).congr _ ⟨fun _ m => v.price _ m.1,fun _ _ _ _ => rfl⟩
    rw [← v.names _ p,v.area p,v.names _ p]
  refine ⟨⟨?_,fun i p => (f i p).face,?_,?_,?_,?_,?_⟩,f⟩
  · intro i p; rw [v.names _ p,v.names _ (q.internal p),q.fixed i p]
  · intro i j p r z
    rw [v.names _ p,v.names _ r]; exact q.block _ _ p r z
  · intro i j p r z
    rw [v.price _ p,v.price _ r]
    exact q.price _ _ p r (by rw [← v.cells _ _ p r];exact z)
  · intro i j p r; rw [v.cells _ _ p r,v.cells _ _ r p,q.skew _ _ p r]
  · intro i p; rw [v.cells _ _ p p,q.diag _ p]
  · intro i j p r z
    rw [v.names _ p,v.names _ r]
    exact q.border _ _ p r (by rw [← v.cells _ _ p r];exact z)

theorem normal {n : ℕ} (q : Tier.Cache P Y C x M)
    (s : Tier.Normal n Y C x) : Tier.Normal n Y C y := by
  intro i p; rw [v.area p,v.names _ p,v.node _ (q.internal p)]
  exact s i p

omit [Fintype V] in
theorem clear (q : Tier.Cache P Y C x M)
    (s : Tier.Clear Y C x t) : Tier.Clear Y C y t := by
  intro i p; rw [v.area p,v.names _ p,v.node _ (q.internal p)]
  exact s i p

end Lens

end Conform

end
end FastLDMI.Gliding
