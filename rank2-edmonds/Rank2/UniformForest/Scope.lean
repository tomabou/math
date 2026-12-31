import Rank2.UniformForest.Detect

set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest Online
namespace Activation

variable {A : Wire} {c d : ℕ}
    {E : Support m} {pins : Pointers E p}
     {r : Bank A (Line m) (Fin n)} {e : Fin n → Fin p}

structure Scope (A : Wire) (m n p : ℕ) where
  E : Support m
  pins : Pointers E p
  r : Bank A (Line m) (Fin n)
  e : Fin n → Fin p

def Site (c b : ℕ) (x : Scope A m n p) :=
  Panel x.r c b → FF' (Expansion.detect x.pins x.e x.r) (Panel.picture x.pins x.e) c (m*2+5)

@[noinline] def inspectRun {K : Type} [Field K] [DecidableEq K]
    (g : Guard (Scope A m n p)) (v : Panel g.spec.r c b) (h : K → ℕ) (x : Storage A K) :=
  (v.detect g.spec.pins g.spec.e).run h x

@[noinline] def inspect (c b : ℕ) (g : Guard (Scope A m n p)) :
    Site c b g.spec :=
  fun v =>
  { run := fun h x => inspectRun g v h x
    ok := (v.detect g.spec.pins g.spec.e).ok
    same := (v.detect g.spec.pins g.spec.e).same }

@[macro_inline] def scan (v : Panel r c b) (pins : Pointers E p) (e : Fin n → Fin p) :
    FF' (Expansion.detect pins e r) (Panel.picture pins e) c (m*2+5) :=
  Guard.call (P:=Site c b) (inspect c b) (Scope.mk E pins r e) v

end Activation
end Rank2.UniformForest
