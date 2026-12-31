import Rank2.UniformForest.InspectFiles
import Rank2.OnlineDelay.Entry
import Rank2.UniformForest.Connect

set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Online Circuit Epoch
namespace Inspect

variable {n m p d c t b w k z u a h : ℕ}
    {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {r : Registers A s d n} {q : Meso.Delay.Handler m n p s.delay}
    {y : Sight A s.Y}

namespace Files

@[macro_inline] def liftLeftG {i₀ : ℕ}
    (g : Guard (Code A (Meso.Delay.Held m n p i₀)))
    (x : EC g.spec c a) (u : ℕ) (hu : u=i₀) (hc : 4096 ≤ c)
    (i : Fin n) (j : Line m) :
    EC (Bank.pull g.spec (Meso.Delay.left m n p i₀) i j) c (a+1) := by
  subst i₀
  exact x.seq ((OnlineDelay.leftEC m n p u i j).mono hc le_rfl)

@[macro_inline] def liftLeft {i₀ : ℕ}
    {y : Code A (Meso.Delay.Held m n p i₀)}
    (x : EC y c a) (u : ℕ) (hu : u=i₀) (hc : 4096 ≤ c)
    (i : Fin n) (j : Line m) :
    EC (Bank.pull y (Meso.Delay.left m n p i₀) i j) c (a+1) :=
  Guard.call (P:=fun y : Code A (Meso.Delay.Held m n p i₀) =>
    EC y c a → EC (Bank.pull y (Meso.Delay.left m n p i₀) i j) c (a+1))
    (fun g x => liftLeftG g x u hu hc i j) y x

@[macro_inline] def present (t : Files r c a) (v : Background s)
    (hc : 4096 ≤ c) (ha : a+1 ≤ c) :
    Live r c (a+1) where
  held := t.held.mono le_rfl (by omega)
  left := liftLeft t.held v.depth v.held hc
  main i j := (((t.main.atIdx i ha).atIdx j (by omega))).mono le_rfl (by omega)
  live i := (((t.live.atIdx i ha).atIdx () (by omega))).mono le_rfl (by omega)

@[macro_inline] def source (t : Files r c a) :=
  t.held.pair (t.point.pair (t.live.pair t.saved))

abbrev size (a t : ℕ) := a+(a+(a+a+1)+1)+1+t+1

@[macro_inline] def base (x : Files r c a) (e : OnlineDelay.Access q c t)
    (hc : size a t+1 ≤ c) :
    Reader (r.depot q).base c (size a t) where
  slot i := x.source.seq (e.base.slot i)
  room := hc

@[macro_inline] def display (x : Files r c a) (e : OnlineDelay.Access q c t) :
    Display (r.depot q) c (size a t) :=
  e.display.pull x.source

end Files
end Inspect
end Rank2.UniformForest

