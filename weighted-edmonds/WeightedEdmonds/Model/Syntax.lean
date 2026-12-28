import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log

/-!
# Unit cost arithmetic and comparison pseudocode

The syntax does not contain semantic maps, oracles, unbounded field
constants, cost literals or a means to inspect a whole array in one step.
For each fixed rank bound, a program is independent of the size and contents of its input.

A pair stores two handles. A vector is a persistent array of handles.
Copying a handle shares data. The entry operations are projections,
indexing and the individual writes in tabulation. Index values, signed
integers and base field elements have different operations.
-/
noncomputable section
namespace Cost

inductive Val (K : Type) where
  | nat (a : ℕ)
  | int (z : ℤ)
  | fld (x : K)
  | pair (a b : Val K)
  | vec (n : ℕ) (f : Fin n → Val K)

def nb (n : ℕ) := Nat.log 2 n + 1
def ib (z : ℤ) := nb z.natAbs + 1

namespace Val
variable {K : Type}

def height (H : K → ℕ) : Val K → ℕ
  | .nat n => nb n
  | .int z => ib z
  | .fld a => H a
  | .pair a b => max (height H a) (height H b)
  | .vec n f => max (nb n) (Finset.univ.sup fun i => height H (f i))

def asN : Val K → ℕ | .nat a => a | _ => 0
def asZ : Val K → ℤ | .int a => a | _ => 0
def asK [Zero K] : Val K → K | .fld a => a | _ => 0
def fst : Val K → Val K | .pair a _ => a | _ => .nat 0
def snd : Val K → Val K | .pair _ b => b | _ => .nat 0
def length : Val K → ℕ | .vec n _ => n | _ => 0
def get (a : Val K) (i : ℕ) : Val K :=
  match a with
  | .vec n f => if h : i < n then f ⟨i,h⟩ else .nat 0
  | _ => .nat 0

open scoped Classical in
def flag (p : Prop) : Val K := .nat (if p then 1 else 0)
end Val

/-- Comparisons yield a zero/one flag. Only zero and one are available
as field or index constants. Larger constants require arithmetic. -/
inductive Op where
  | copy | fst | snd | get | length
  | zeroN | oneN | add | sub | mul | le | eq
  | castZ | toNat | negZ | addZ | subZ | mulZ | leZ | eqZ
  | zeroK | oneK | negK | addK | subK | mulK | invK | isZero

namespace Op
open Val
variable {K : Type} [Field K]

def apply (x : Val K) : Op → Val K
  | .copy => x
  | .fst => x.fst
  | .snd => x.snd
  | .get => x.fst.get x.snd.asN
  | .length => .nat x.length
  | .zeroN => .nat 0
  | .oneN => .nat 1
  | .add => .nat (x.fst.asN + x.snd.asN)
  | .sub => .nat (x.fst.asN - x.snd.asN)
  | .mul => .nat (x.fst.asN * x.snd.asN)
  | .le => flag (x.fst.asN ≤ x.snd.asN)
  | .eq => flag (x.fst.asN = x.snd.asN)
  | .castZ => .int x.asN
  | .toNat => .nat x.asZ.toNat
  | .negZ => .int (-x.asZ)
  | .addZ => .int (x.fst.asZ + x.snd.asZ)
  | .subZ => .int (x.fst.asZ - x.snd.asZ)
  | .mulZ => .int (x.fst.asZ * x.snd.asZ)
  | .leZ => flag (x.fst.asZ ≤ x.snd.asZ)
  | .eqZ => flag (x.fst.asZ = x.snd.asZ)
  | .zeroK => .fld 0
  | .oneK => .fld 1
  | .negK => .fld (-x.asK)
  | .addK => .fld (x.fst.asK + x.snd.asK)
  | .subK => .fld (x.fst.asK - x.snd.asK)
  | .mulK => .fld (x.fst.asK * x.snd.asK)
  | .invK => .fld x.asK⁻¹
  | .isZero => flag (x.asK = 0)

/-- Binary arithmetic reads two components and performs one operation.
Lookup also reads the length, tests the index, branches, and reads an
in-bounds entry or writes the default zero. Inversion tests for zero,
branches, then writes zero or takes a genuine inverse. The two index
operations saturating at zero use a charged test and branch, too. -/
def steps : Op → ℕ
  | .get => 6
  | .sub => 5
  | .add | .mul | .le | .eq
  | .addZ | .subZ | .mulZ | .leZ | .eqZ | .addK | .subK | .mulK => 3
  | .invK | .toNat => 3
  | _ => 1
end Op

inductive Prog where
  | atom (o : Op)
  | seq (p q : Prog)
  | pair (p q : Prog)
  | cond (test yes no : Prog)
  | tab (len body : Prog)
  | loop (len init body : Prog)

structure Result (K : Type) where
  out : Val K
  time : ℕ
  peak : ℕ

namespace Prog
variable {K : Type} [Field K] (H : K → ℕ)

-- Results are combined by fixed accounting rules. Summing over the
-- independent array bodies implements sequential tabulation.
def series (a b : Result K) : Result K :=
  ⟨b.out, a.time + b.time, max a.peak b.peak⟩

def both (a b : Result K) : Result K :=
  ⟨.pair a.out b.out, a.time + b.time + 2, max a.peak b.peak⟩

def branch (t l r : Result K) : Result K :=
  let b := if t.out.asN = 0 then r else l
  ⟨b.out, t.time + b.time + 1, max t.peak b.peak⟩

-- Initial counter, terminal comparison and branch, array length, then per iteration
-- comparison, branch, passing two argument handles, write, increment.
def table (q : Result K) (f : Fin q.out.asN → Result K) : Result K :=
  ⟨.vec q.out.asN (fun i => (f i).out),
    q.time + 4 + ∑ i, ((f i).time + 6),
    max q.peak (max (nb q.out.asN) (Finset.univ.sup fun i => (f i).peak))⟩

-- Each iteration compares and branches, prepares x,(j,state), runs the body, updates
-- the state handle and increments the counter. The input peak of the
-- loop also counts the final value of the counter.
def count (q a : Result K) (f : Val K → Result K) (x : Val K) : ℕ → Result K
  | 0 => ⟨a.out,q.time + a.time + 4,max q.peak (max (nb q.out.asN) a.peak)⟩
  | j+1 =>
    let p := count q a f x j
    let b := f (.pair x (.pair (.nat j) p.out))
    ⟨b.out,p.time + b.time + 8,max p.peak b.peak⟩

/-- Denotational execution with cost and peak size. A conditional
charges just its selected branch. The height instrument is read-only. -/
def run : Prog → Val K → Result K
  | .atom op, x => ⟨op.apply x, op.steps, (op.apply x).height H⟩
  | .seq p q, x =>
    let a := run p x
    series a (run q a.out)
  | .pair p q, x => both (run p x) (run q x)
  | .cond t l r, x => branch (run t x) (run l x) (run r x)
  | .tab n p, x =>
    let q := run n x
    table q (fun i => run p (.pair x (.nat i.val)))
  | .loop n a p, x =>
    let q := run n x
    count q (run a x) (run p) x q.out.asN

end Prog
end Cost

end

section
/-! Elementary size bounds for nonnegative and signed integers. -/
namespace Cost

theorem nb_le (n : ℕ) : nb n ≤ n + 1 := by
  unfold nb; exact Nat.add_le_add_right (Nat.log_le_self _ _) _

theorem nb_mono {a b : ℕ} (h : a ≤ b) : nb a ≤ nb b :=
  Nat.add_le_add_right (Nat.log_mono_right h) _

end Cost

end

noncomputable section
namespace Cost

variable {K : Type} {H : K → ℕ} [Field K]

namespace Prog

theorem output_le (p : Prog) (x : Val K) :
    ((run H p x).out).height H ≤ (run H p x).peak := by
  induction p generalizing x with
  | atom => exact le_rfl
  | seq p q _ ih => exact (ih _).trans (le_max_right ..)
  | pair p q ih jh =>
    simp only [run,both,Val.height]
    exact max_le_max (ih x) (jh x)
  | cond t l r _ il ir =>
    rw [run,branch]
    dsimp only
    split
    · exact (ir _).trans (le_max_right ..)
    · exact (il _).trans (le_max_right ..)
  | tab n p _ ih =>
    simp only [run,table,Val.height]
    apply le_trans _ (le_max_right ..)
    apply max_le_max le_rfl
    exact Finset.sup_mono_fun (fun i _ => ih _)
  | loop n a p _ ia ip =>
    rw [run]
    generalize (run H n x) = q
    generalize q.out.asN = j
    induction j with
    | zero => exact (ia x).trans ((le_max_right ..).trans (le_max_right ..))
    | succ j _ => rw [count]; exact (ip _).trans (le_max_right ..)

end Prog
end Cost

end

section
/-! Binary lengths under basic arithmetic. -/
namespace Cost

theorem lt_two_nb (n : ℕ) : n < 2 ^ nb n := Nat.lt_pow_succ_log_self (by decide) _

theorem nb_of_lt {a n : ℕ} (h : a < 2^n) (hp : 0 < n) : nb a ≤ n :=
  Nat.log_lt_of_lt_pow' (Nat.ne_of_gt hp) h

theorem nb_of_le {a n : ℕ} (h : a ≤ 2^n) : nb a ≤ n+1 := by
  exact (nb_mono h).trans (by simp [nb,Nat.log_pow (by decide : 1 < 2)])

theorem nb_mul (a b : ℕ) : nb (a*b) ≤ nb a + nb b := by
  apply nb_of_lt _ (by unfold nb; omega)
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (lt_two_nb a) (lt_two_nb b)

theorem nb_add (a b : ℕ) : nb (a+b) ≤ max (nb a) (nb b) + 1 := by
  apply nb_of_lt _ (Nat.succ_pos _)
  rw [pow_succ,Nat.mul_two]
  exact Nat.add_lt_add ((lt_two_nb _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
    ((lt_two_nb _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..)))

theorem ib_neg (z : ℤ) : ib (-z) = ib z := by simp [ib]

theorem ib_add (z w : ℤ) : ib (z+w) ≤ ib z + ib w := by
  have e := (nb_mono (Int.natAbs_add_le z w)).trans (nb_add ..)
  unfold ib; omega

theorem ib_mul (z w : ℤ) : ib (z*w) ≤ ib z + ib w := by
  unfold ib
  rw [Int.natAbs_mul]
  have h := nb_mul z.natAbs w.natAbs
  omega

end Cost

end
