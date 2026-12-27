import SCGates
import SCNat
import Mathlib.Tactic.Ring

/-!
# Certified bit costs for unsigned arithmetic

At every recursive step the output of the recursive call is paired with
local data and passed once to the finishing circuit. In particular splitting
a carry from the returned word does not repeat any recursive work.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Binary

def word (X : Type) : {w : ℕ} → (v : Bits w) → Circuit (fun _ : X => v) (2*w+1)
  | 0, _ => Circuit.unit X
  | _+1, v => ((Circuit.bit (low v)).cons (word X (high v))).weaken (by omega)

def cTest : (w : ℕ) → Circuit (@test w) (10*(w+1))
  | 0 => (Circuit.bit true).weaken (by decide)
  | w+1 => by
    let x := Circuit.arg (Bits (w+1))
    let hi := x.tail.feed (cTest w)
    -- Only the false branch needs the recursive zero test.
    exact ((x.head.branch (Circuit.bit false) hi).congr
      (g := @test (w+1)) (fun v => by rw [test]; cases low v <;> rfl)).weaken (by omega)

def cRipple (sub : Bool) : (w : ℕ) → Circuit (@ripple sub w) (100*(w+1))
  | 0 => by
    let p := Circuit.arg (RippleInput 0)
    exact ((Circuit.unit _).pair p.snd.snd).weaken (by decide)
  | w+1 => by
    let p := Circuit.arg (RippleInput (w+1))
    let x := p.fst.head
    let y := p.snd.fst.head
    let c := p.snd.snd
    let next := p.fst.tail.pair (p.snd.fst.tail.pair (Circuit.ternary (carry sub) x y c))
    let out := (Circuit.ternary digit x y c).pair (next.feed (cRipple sub w))
    let u := Circuit.arg (Bool × Bits w × Bool)
    exact (out.feed ((u.fst.cons u.snd.fst).pair u.snd.snd)).weaken (by omega)

def cMulFinish (w : ℕ) : Circuit (@mulFinish w) (1000*(w+1)) := by
  let p := Circuit.arg (Bool × Bits w × Bits w)
  let add := cRipple false w
  let double := ((p.snd.snd.pair (p.snd.snd.pair (.bit false))).feed add).fst
  let step := ((double.pair (p.snd.fst.pair (.bit false))).feed add).fst
  exact (p.fst.branch step double).weaken (by omega)

def cTimes (w : ℕ) : (n : ℕ) → Circuit (@times w n) (2000*(n+1)*(w+1))
  | 0 => (word _ (blank w)).weaken (by ring_nf; omega)
  | n+1 => by
    let p := Circuit.arg (Bits (n+1) × Bits w)
    let recOut := (p.fst.tail.pair p.snd).feed (cTimes w n)
    let ctx := p.fst.head.pair (p.snd.pair recOut)
    exact (ctx.feed (cMulFinish w)).weaken (by ring_nf; omega)

def cDivFinish (w n : ℕ) : Circuit (@divFinish n w) (1000*(w+1)) := by
  let p := Circuit.arg (Bool × Bits w × (Bits n × Bits w))
  let r := p.snd.snd.snd
  let s := ((r.pair (r.pair p.fst)).feed (cRipple false w)).fst
  let a := (s.pair (p.snd.fst.pair (.bit false))).feed (cRipple true w)
  let q := (Circuit.unary (!·) a.snd).cons p.snd.snd.fst
  exact (q.pair (a.snd.branch s a.fst)).weaken (by omega)

def cDivide (w : ℕ) : (n : ℕ) → Circuit (@divide w n) (2000*(n+1)*(w+1))
  | 0 => ((Circuit.unit _).pair (word _ (blank w))).weaken (by ring_nf; omega)
  | n+1 => by
    let p := Circuit.arg (Bits (n+1) × Bits w)
    let recOut := (p.fst.tail.pair p.snd).feed (cDivide w n)
    let ctx := p.fst.head.pair (p.snd.pair recOut)
    exact (ctx.feed (cDivFinish w n)).weaken (by ring_nf; omega)

end BoundedRank.Binary
