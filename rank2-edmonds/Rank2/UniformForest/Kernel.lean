import Rank2.UniformForest.Refresh
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest Fast Expansion
namespace Activation
variable {A B : Wire} {c d : ℕ}
    {e : Fin n → Fin p} {z : Code A (Point d)}
    {r : Code A (Mat (Line m) (Fin n))} {V : Code A (Mat (Fin p) Unit)}
    {f : Bank A (Line m) (Line m)} {uV : Bank A (Line m) Unit}
    {W : Code A (Point n)} {Y : Code A Scalar}
    {s : Separate d (m*2) n} {q : Avoid d (m*4) 2}

structure Kernel (A : Wire) (m n p d : ℕ) where
  old : Memory m p
  z : Code A (Point d)
  route : Fin n → Fin p
  panel : Code A (Mat (Line m) (Fin n))
  v : Code A (Mat (Fin p) Unit)
  live : Bank A (Line m) Unit
  core : Bank A (Line m) (Line m)
  apart : Separate d (m*2) n
  avoid : Avoid d (m*4) 2

def Result (D : Sheet m) (c b : ℕ) (x : Kernel A m n p d) :=
  Feeds x.z x.route x.panel x.v x.live x.core x.apart x.avoid c b →
  Describes D x.old →
  EC (refresh x.old x.z x.route x.panel x.v x.live x.core x.apart x.avoid)
    c (3*b+580)

@[noinline] def calculateRun {K : Type} [Field K] [DecidableEq K]
    (D : Sheet m) (c b : ℕ) (g : Guard (Kernel A m n p d))
    (v : Feeds g.spec.z g.spec.route g.spec.panel g.spec.v g.spec.live g.spec.core
      g.spec.apart g.spec.avoid c b) (hd : Describes D g.spec.old)
    (h : K → ℕ) (x : Storage A K) := (v.update hd).run h x

@[noinline] def calculate (D : Sheet m) (c b : ℕ) (g : Guard (Kernel A m n p d)) :
    Result D c b g.spec := fun feed hd =>
  { run := fun h x => calculateRun D c b g feed hd h x
    ok := (feed.update hd).ok
    same := (feed.update hd).same }

@[macro_inline] def Feeds.fresh {D : Sheet m} {M : Memory m p}
    (F : Feeds z e r V uV f s q c b) (hd : Describes D M) :
    EC (refresh M z e r V uV f s q) c (3*b+580) :=
  Guard.call (P:=Result D c b) (calculate D c b)
    (Kernel.mk M z e r V uV f s q) F hd

end Activation
end Rank2.UniformForest
