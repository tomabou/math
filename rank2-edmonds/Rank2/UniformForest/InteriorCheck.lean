import Rank2.UniformForest.InteriorWalk
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Forest.Screening
structure Check (A : Wire) (m p : ℕ) where
  Y : Memory m p
  Q : Y.nodes → Code A Flag

namespace Check

variable (g : Guard (Check A m p)) (u : Bool)
    (q : ∀ i : Queue.Ref g.spec.Y, EC (g.spec.Q i.idx) c b)
    (hc : b+6 ≤ c) (l : List (Queue.Ref g.spec.Y))

@[noinline,nospecialize] def execute
    (h : K → ℕ) (y : Storage A K) :=
  (scan u rfl q hc l).run h y

@[noinline,nospecialize] def play :
    FF' (walk u g.spec.Q (l.map Queue.Ref.idx)) Answer.view c (2+UniformDense.fillW m 32+1) where
  run h y := execute g u q hc l h y
  ok := (scan u rfl q hc l).ok
  same := (scan u rfl q hc l).same

end Check
end Rank2.UniformForest.Interior
