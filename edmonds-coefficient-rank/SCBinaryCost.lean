import SCWordCost
import SCBinary
import ModelPoly

/-!
# Cubic simulation of a rational instruction by Boolean gates

The width is fixed before the input words are read. Multiplication and
restoring division each use quadratic time. The gcd performs twice the
word width many divisions, giving the common cubic allowance below.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Binary

def simCost (H : ℕ) := 1000000*(2*H+3)^3

theorem simCost_poly {X : Type} {s H : X → ℕ} (h : PBound s H) :
    PBound s (fun x => simCost (H x)) :=
  (PBound.const 1000000).mul ((((PBound.const 2).mul h).add (.const 3)).pow 3)

theorem simCost_pos (H : ℕ) : 1 ≤ simCost H := by
  unfold simCost
  ring_nf
  omega

def cNorm (w : ℕ) : Circuit (@norm w) (15000*(w+1)^3) := by
  let p := Circuit.arg (Pair w)
  let g := (p.fst.snd.pair p.snd.snd).feed (cGcd w)
  let t := Circuit.arg (Pair w × Bits w)
  let n := (t.fst.fst.pair t.snd).feed (cQuotient w)
  let d := (t.fst.snd.pair t.snd).feed (cQuotient w)
  exact ((p.pair g).feed (n.pair d)).weaken (by ring_nf; omega)

def cRawAdd (w : ℕ) : Circuit (@rawAdd w) (12000*(w+1)^2) := by
  let x := Circuit.arg (Pair w × Pair w)
  let u := (x.fst.fst.pair x.snd.snd).feed (cProduct w)
  let v := (x.fst.snd.pair x.snd.fst).feed (cProduct w)
  let d := (x.fst.snd.pair x.snd.snd).feed (cProduct w)
  exact (((u.pair v).feed (cPlus w)).pair d).weaken (by ring_nf; omega)

def cRawMul (w : ℕ) : Circuit (@rawMul w) (8000*(w+1)^2) := by
  let x := Circuit.arg (Pair w × Pair w)
  let n := (x.fst.fst.pair x.snd.fst).feed (cProduct w)
  let d := (x.fst.snd.pair x.snd.snd).feed (cProduct w)
  exact (n.pair d).weaken (by ring_nf; omega)

def cNeg (w : ℕ) : Circuit (@opNeg w) 20 := by
  let x := Circuit.arg (Pair w)
  exact ((x.fst.feed (cNegate w)).pair x.snd).weaken (by decide)

def cZeroTest (w : ℕ) : Circuit (@opIsZero w) (20*(w+1)) := by
  let x := Circuit.arg (Pair w)
  exact (x.fst.snd.feed (cTest w)).weaken (by omega)

def cInv (w : ℕ) : Circuit (@opInv w) (30*(w+1)) := by
  let x := Circuit.arg (Pair w)
  exact ((cZeroTest w).branch x (x.snd.pair x.fst)).weaken (by omega)

def cAdd (w : ℕ) : Circuit (@opAdd w) (30000*(w+1)^3) :=
  ((cRawAdd w).feed (cNorm w)).weaken (by ring_nf; omega)

def cMul (w : ℕ) : Circuit (@opMul w) (30000*(w+1)^3) :=
  ((cRawMul w).feed (cNorm w)).weaken (by ring_nf; omega)

def cSub (w : ℕ) : Circuit (@opSub w) (40000*(w+1)^3) := by
  let x := Circuit.arg (Pair w × Pair w)
  exact ((x.fst.pair (x.snd.feed (cNeg w))).feed (cAdd w)).weaken (by ring_nf; omega)

def cDiv (w : ℕ) : Circuit (@opDiv w) (40000*(w+1)^3) := by
  let x := Circuit.arg (Pair w × Pair w)
  exact ((x.fst.pair (x.snd.feed (cInv w))).feed (cMul w)).weaken (by ring_nf; omega)

/-- Each sign and each magnitude bit of a static constant costs a gate. -/
def constant (H : ℕ) (p : Fraction H) :
    Circuit (fun _ : Unit => p) (simCost H) := by
  let n := (Circuit.bit p.1.1).pair (word Unit p.1.2)
  let d := (Circuit.bit p.2.1).pair (word Unit p.2.2)
  exact (n.pair d).weaken (by unfold simCost; ring_nf; omega)

def unaryFn (w : ℕ) : UnOp → Pair w → Pair w
  | .neg => opNeg
  | .inv => opInv

def binaryFn (w : ℕ) : BinOp → Pair w × Pair w → Pair w
  | .add => opAdd
  | .sub => opSub
  | .mul => opMul
  | .div => opDiv

def unary (H : ℕ) : (op : UnOp) → Circuit (unaryFn (2*H+2) op) (simCost H)
  | .neg => (cNeg _).weaken (by unfold simCost; ring_nf; omega)
  | .inv => (cInv _).weaken (by unfold simCost; ring_nf; omega)

def binary (H : ℕ) : (op : BinOp) → Circuit (binaryFn (2*H+2) op) (simCost H)
  | .add => (cAdd _).weaken (by unfold simCost; ring_nf; omega)
  | .sub => (cSub _).weaken (by unfold simCost; ring_nf; omega)
  | .mul => (cMul _).weaken (by unfold simCost; ring_nf; omega)
  | .div => (cDiv _).weaken (by unfold simCost; ring_nf; omega)

def isZero (H : ℕ) : Circuit (@opIsZero (2*H+2)) (simCost H) :=
  (cZeroTest _).weaken (by unfold simCost; ring_nf; omega)

end BoundedRank.Binary
