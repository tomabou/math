import Rank2.OnlineInner.Packet

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Sack Internal.Sack.Spin Internal.Surface
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Rotation

/-! The same arithmetic expression is used as a point test and as
a source of coefficient vectors. Track both traversals compositionally. -/
structure Formula (p : PowerF Payload) where
  coeff : EP p
  point : EC (unitValue p) 256 64

namespace Formula
variable {p q : PowerF Payload}

@[macro_inline] def fixed {r : Code Payload Scalar} (e : EC r 256 a)
    (ha : a+1 ≤ 64 := by decide) : Formula (.fixed r) :=
  ⟨EP.fixed e ha,e.up (by omega)⟩

def indeterminate : Formula .variableX := ⟨EP.variableX,(EC.lit true).up (by decide)⟩

@[macro_inline] def cast (x : Formula p) (h : p = q) : Formula q := h ▸ x

@[noinline,nospecialize] def addCore (P Q : Guard (PowerF Payload))
    (x : Formula P.spec) (y : Formula Q.spec) : Formula (.add P.spec Q.spec) :=
  ⟨x.coeff.add y.coeff,(x.point.add y.point).up (by decide)⟩

@[macro_inline] def add (x : Formula p) (y : Formula q) : Formula (.add p q) :=
  (addCore (Guard.wrap p) (Guard.wrap q)
    (x.cast (Guard.spec_wrap _).symm) (y.cast (Guard.spec_wrap _).symm)).cast
      (by simp only [Guard.spec_wrap])

@[noinline,nospecialize] def subCore (P Q : Guard (PowerF Payload))
    (x : Formula P.spec) (y : Formula Q.spec) : Formula (.sub P.spec Q.spec) :=
  ⟨x.coeff.sub y.coeff,(x.point.sub y.point).up (by decide)⟩

@[macro_inline] def sub (x : Formula p) (y : Formula q) : Formula (.sub p q) :=
  (subCore (Guard.wrap p) (Guard.wrap q)
    (x.cast (Guard.spec_wrap _).symm) (y.cast (Guard.spec_wrap _).symm)).cast
      (by simp only [Guard.spec_wrap])

@[noinline,nospecialize] def mulCore (P Q : Guard (PowerF Payload))
    (x : Formula P.spec) (y : Formula Q.spec) : Formula (.mul P.spec Q.spec) :=
  ⟨x.coeff.mul y.coeff,(x.point.mul y.point).up (by decide)⟩

@[macro_inline] def mul (x : Formula p) (y : Formula q) : Formula (.mul p q) :=
  (mulCore (Guard.wrap p) (Guard.wrap q)
    (x.cast (Guard.spec_wrap _).symm) (y.cast (Guard.spec_wrap _).symm)).cast
      (by simp only [Guard.spec_wrap])

def one (i j : Fin 2) : Formula (SquareF.unit Payload i j) :=
  fixed (EC.lit (decide (i = j)))

end Formula

structure Frame (p : Spin Payload) where
  base : Formula p.base
  num : ∀ i j, Formula (p.num i j)

namespace Frame
variable {p : Spin Payload} {F : PowerF Payload}

def start : Frame Spin.start where
  base := Formula.fixed (EC.lit true)
  num i j := Formula.fixed (by emit_ec : EC (.get .snd i j) 256 8)

def left : Formula stage₁ := Formula.indeterminate.mul (Formula.fixed (EC.fst.seq EC.fst))
def right : Formula stage₂ := Formula.indeterminate.mul (Formula.fixed (EC.fst.seq EC.snd))

@[macro_inline] def wall (x : Frame p) (v : Fin 8) (f : Formula F) (i j : Fin 2) :
    Formula (p.wall v F i j) :=
  (x.base.mul (Formula.one i j)).sub (f.mul (x.num (vector v i) (vector v j)))

@[macro_inline] def det (x : Frame p) (v : Fin 8) (f : Formula F) :
    Formula (SquareF.det (p.wall v F)) :=
  ((x.wall v f 0 0).mul (x.wall v f 1 1)).sub
    ((x.wall v f 0 1).mul (x.wall v f 1 0))

@[macro_inline] def adj (x : Frame p) (v : Fin 8) (f : Formula F) (i j : Fin 2) :
    Formula (SquareF.adj (p.wall v F) i j) := by
  unfold SquareF.adj
  split
  · exact x.wall v f (1-i) (1-j)
  · exact (Formula.fixed (EC.lit false)).sub (x.wall v f i j)

@[macro_inline] def column (x : Frame p) (v : Fin 8) (f : Formula F) (i : Fin 2) (j : Ax 8) :
    Formula (p.column v F i j) :=
  ((x.adj v f i 0).mul (x.num (vector v 0) j)).add
    ((x.adj v f i 1).mul (x.num (vector v 1) j))

@[macro_inline] def pivot (x : Frame p) (v : Fin 8) (f : Formula F) :
    Frame (p.pivot v F) :=
  let d := x.det v f
  ⟨d.mul x.base, fun i j =>
    (d.mul (x.num i j)).add
      (f.mul (((x.num i (vector v 0)).mul (x.column v f 0 j)).add
        ((x.num i (vector v 1)).mul (x.column v f 1 j))))⟩

@[noinline,nospecialize] def first : Frame Spin.first := start.pivot 5 left
@[noinline,nospecialize] def second : Frame Spin.second := first.pivot 4 right

end Frame

end Rotation

end Rank2.OnlineInner

