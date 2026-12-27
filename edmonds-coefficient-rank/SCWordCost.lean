import SCNatCost
import SCWord

/-!
# Certified bit costs for the Euclidean loop and signed arithmetic
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Binary

def cGStep (w : ℕ) : Circuit (@gStep w) (3000*(w+1)^2) := by
  let x := Circuit.arg (Bits w × Bits w)
  let r := ((x.snd.pair x.fst).feed (cDivide w w)).snd
  exact ((x.fst.feed (cTest w)).branch x (r.pair x.fst)).weaken (by ring_nf; omega)

def cGcd (w : ℕ) : Circuit (@gcdWord w) (7000*(w+1)^3) :=
  ((cGStep w).iterate (2*w)).snd.weaken (by ring_nf; omega)

def cNegate (w : ℕ) : Circuit (@negate w) 10 := by
  let x := Circuit.arg (Signed w)
  exact ((Circuit.unary (!·) x.fst).pair x.snd).weaken (by decide)

def cProduct (w : ℕ) : Circuit (@product w) (3000*(w+1)^2) := by
  let x := Circuit.arg (Signed w × Signed w)
  let s := Circuit.binary (· ^^ ·) x.fst.fst x.snd.fst
  let z := (x.fst.snd.pair x.snd.snd).feed (cTimes w w)
  exact (s.pair z).weaken (by ring_nf; omega)

def cPlus (w : ℕ) : Circuit (@plus w) (1000*(w+1)) := by
  let p := Circuit.arg (Signed w × Signed w)
  let x := p.fst
  let y := p.snd
  let s := Circuit.binary (· ^^ ·) x.fst y.fst
  let xy := x.snd.pair (y.snd.pair (.bit false))
  let yx := y.snd.pair (x.snd.pair (.bit false))
  let add := x.fst.pair (xy.feed (cRipple false w)).fst
  let r := xy.feed (cRipple true w)
  let swap := y.fst.pair (yx.feed (cRipple true w)).fst
  let sub := r.snd.branch swap (x.fst.pair r.fst)
  exact (s.branch sub add).weaken (by omega)

def cQuotient (w : ℕ) : Circuit (@quotient w) (3000*(w+1)^2) := by
  let p := Circuit.arg (Signed w × Bits w)
  let z := (p.fst.snd.pair p.snd).feed (cDivide w w)
  exact (p.fst.fst.pair z.fst).weaken (by ring_nf; omega)

end BoundedRank.Binary
