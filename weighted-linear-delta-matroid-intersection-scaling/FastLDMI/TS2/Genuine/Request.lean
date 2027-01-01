import FastLDMI.TS2.Glue.Leaf

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Genuine

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

/-- Unweighted records use actual supports, each of which realizes the
corresponding ray for every probe. -/
structure Valid (k : U) (T : Table U K) (u : Record U K) : Prop extends Board k u where
  actual : ∀ i ∈ u.indices, ∃ p, proposal k T (· ⊆ univ) (u.pick i) p ∧
    ∀ r : U → K, p.reads r ↔ r ⬝ᵥ u.vector i ≠ 0

structure Done (P : Input V K) (C : V → Prop) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (X : Info V K) : Prop where
  supported : Contained C X
  correct : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    ∀ k, e k = h → Valid k (P.tile e q L) (X.read e)

def Open (P : Input V K) (C : V → Prop) (x : Bed V K) (L : Matrix V V K)
    (X : Info V K) :=
  ∀ i, C i → Done P (region C x.m (x.m i)) (x.m i) x.q L X

end Genuine

end
end FastLDMI.TS2
