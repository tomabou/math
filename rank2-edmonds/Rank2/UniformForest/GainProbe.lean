import Rank2.UniformForest.Gain
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}


open Forest.Micro Queue OnlineMicro
variable {L : Bank A Unit (Line m)} {D : Code A (Point m)}

namespace Gain


variable (q₀ : Guard (Circuit.Reader A (Key m (Channel p) Unit)))
    (Z₀ : Guard (Code A (Point d))) (L₀ : Guard (Bank A Unit (Line m)))
    (hd : 15 ≤ d) (z : EC Z₀.spec c t) (v : Reader q₀.spec c t)
    (r : ∀ i j, EC (L₀.spec i j) c t)
    (e : Badge m p) (k : Choice) (hc : 65536+4*t ≤ c)

@[noinline,nospecialize] def gateRun (h : K → ℕ) (y : Storage A K) :=
  (check hd z v r e k hc).run h y

@[noinline,nospecialize] def gate :
    EC (verify hd Z₀.spec q₀.spec L₀.spec (e.column q₀.spec) e.i e.j k) c 1024 where
  run h y := gateRun q₀ Z₀ L₀ hd z v r e k hc h y
  ok := fun h _ _ hx => (check hd z v r e k hc).ok h hx
  same := fun h g y => (check hd z v r e k hc).same h g y

end Gain
end Rank2.UniformForest.Interior
