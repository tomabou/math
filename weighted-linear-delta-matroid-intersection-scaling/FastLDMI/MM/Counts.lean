import FastLDMI.MM.Run

/-!
Exact expansion of the charges of the multiplication syntax. These
quantities are derived from the interpreter by the theorems in this file.
In particular the constants in the scalar loops are checked by reduction.
-/

namespace FastLDMI.MM
namespace Counts

def fixed {m : Nat} (f : Fin m → Nat) := 1 + (2 + visits f (List.finRange m))

def literal : Int → Nat
  | .ofNat i => 1 + 5*i
  | .negSucc i => 1 + (1 + 5*(i+1)) + 2 + 1 + 1

def tensor {m n r : Nat} (w : Tensor Int r m n) : Nat :=
  fixed fun t => fixed fun i => fixed fun j => literal (w t i j)

def startup {a b c r : Nat} (w : Tables Int a b c r) :=
  tensor w.1 + (tensor w.2.1 + tensor w.2.2 + 2) + 2

def linear (p q u v t : Nat) : Nat :=
  11 + loopCost p (13 + loopCost q (1 + loopCost u (3 + loopCost v t)))

def prepare (a b c h : Nat) : Nat :=
  7 + (5 + (linear (a^h) (c^h) a c 93 + linear (c^h) (b^h) c b 95 + 2) + 2) + 2

def collect (a b r h : Nat) : Nat :=
  7 + loopCost (a^(h+1)) (9 + loopCost (b^(h+1)) (1 + loopCost r 76))

def next (a b c r h t : Nat) : Nat :=
  3 + (9 + (1 + loopCost r (prepare a b c h + t + 1)) + 2) + 2 + collect a b r h + 1

def kernel (a b c r : Nat) : Nat → Nat
  | 0 => 96
  | h+1 => next a b c r h (kernel a b c r h)

def pad (k p q : Nat) :=
  12 + (3 + (1 + loopCost k 1) + 2) + 2 + (5 + loopCost p (7 + loopCost q 39)) + 1

def crop (q m n : Nat) :=
  4 + (1 + (1 + loopCost q 1) + 2) + 2 + (5 + loopCost m (7 + loopCost n 39)) + 1

def full {a b c r : Nat} (w : Tables Int a b c r) (m n k h : Nat) :=
  1 + (startup w + (pad k (a^h) (c^h) + pad n (c^h) (b^h) + 2) + 2) + 2 +
    kernel a b c r h + 1 + crop (b^h) m n + 1

end Counts

namespace Program
variable {F A : Type} [Zero F] [One F] [Add F] [Sub F] [Mul F]
variable {m n k a b c r h : Nat}

theorem natural_work (i : Nat) :
    (natural (A := A) (F := F) i).work = 1 + 5*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (natural (A := A) (F := F) i).work + 1 + 2 + 1 + 1 = _
    rw [ih]
    omega

theorem integer_work (i : Int) :
    (integer (A := A) (F := F) i).work = Counts.literal i := by
  cases i with
  | ofNat i => exact natural_work i
  | negSucc i =>
    change 1 + (natural (A := A) (F := F) (i+1)).work + 2 + 1 + 1 = _
    rw [natural_work]
    rfl

theorem pack_work {B : Type} (p : Fin m → Program F A B) :
    (pack p).work = Counts.fixed fun i => (p i).work := rfl

theorem coefficients_work (w : Tensor Int r m n) :
    (coefficients (A := A) (F := F) w).work = Counts.tensor w := by
  simp only [coefficients, pack_work, integer_work, Counts.tensor]

theorem pair_work {B D : Type} (u : Program F A B) (v : Program F A D) :
    (pair u v).work = u.work + v.work + 2 := rfl

theorem load_work (w : Tables Int a b c r) :
    (load (A := A) (F := F) w).work = Counts.startup w := by
  simp only [load, pair_work, coefficients_work, Counts.startup]

theorem prepare_work (a b c r h : Nat) :
    (prepare (F := F) a b c r h).work = Counts.prepare a b c h := by
  simp only [work, prepare, form, tab2, sum2, cell, coef, mul, tab, sum, get, pair, pipe, up, fst, snd,
    extent, rows, cols, mid, prev, left, right, digit, Code.work, Nat.reduceAdd,
    Counts.prepare, Counts.linear]

theorem collect_work (a b c r h : Nat) :
    (collect (F := F) a b c r h).work = Counts.collect a b r h := by
  simp only [work, collect, tab2, cell, coef, mul, tab, sum, get, pair, pipe, up, fst, snd, arg,
    extent, rows, cols, left, right, lo, hi, Code.work, Nat.reduceAdd, Counts.collect]

theorem node_work (p : Program F (Task F a b c r h) (Mat F (a^h) (b^h))) :
    (node p).work = Counts.next a b c r h p.work := by
  rw [Counts.next, ← prepare_work (F := F) (r := r), ← collect_work (F := F) (c := c)]
  simp only [work, node, tab, pair, pipe, fst, snd, arg, extent, left, right, Code.work,
    Nat.reduceAdd]

theorem power_work (a b c r h : Nat) :
    (power (F := F) a b c r h).work = Counts.kernel a b c r h := by
  induction h with
  | zero =>
    simp only [power, work, leaf, tab2, cell, mul, tab, get, pair, pipe, up, fst, snd, arg, tip,
      rows, cols, left, right, Code.work, loopCost, Nat.pow_zero, Nat.reduceAdd, Nat.reduceMul,
      Counts.kernel]
  | succ h ih => rw [power, node_work, ih, Counts.kernel]

theorem full_work (w : Tables Int a b c r) (m n k h : Nat) :
    (full (F := F) w m n k h).work = Counts.full w m n k h := by
  let A := Stack a b c h × Inputs F m n k
  rw [Counts.full, ← load_work (A := A) (F := F), ← power_work (F := F)]
  simp only [work, full, padded, resize, tab2, tab, safe, pair, pipe, up, fst, snd, arg, extent, zero,
    rows, cols, mid, left, right, Code.work, Nat.reduceAdd, Counts.pad, Counts.crop, A]

end Program

/-- An equality with the actual run count. In particular this expression
is uniform over all fields, including all choices of characteristic. -/
theorem Seed.cost_eq (s : Seed) {F : Type} [Zero F] [One F] [Add F] [Sub F] [Mul F]
    {m n k : Nat} (N : Nat) (X : Mat F m k) (Y : Mat F k n) :
    let h := (Dimensions.build s.a s.b s.c s.base s.base_ge N).value.height
    (s.run N X Y).cost = 2 + 27*h + 1 + 2 + Counts.full s.tables m n k h := by
  rw [Seed.run_eq]
  simp only [Seed.work, Dimensions.build_cost, Program.full_work]

end FastLDMI.MM
