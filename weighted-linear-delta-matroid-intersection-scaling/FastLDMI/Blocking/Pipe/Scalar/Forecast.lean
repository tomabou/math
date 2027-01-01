import FastLDMI.Blocking.Pipe.Scalar.SweepPrice

/-! A forecast stores the roots already committed to the next batch, tentative upper bounds and individual balances. Masks are represented by dense bits. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {choice other : Option (Fin n)} {offer : Bid n}

variable {α₀ α₁ : Sweep n}

/-- Cell programs for dense masks. No constructor takes an evaluator or
a price. The arguments are handles to bit/cursor arrays and scalar indices.
Boolean operations are eager. A guard costs one test and an off-slab read
uses a constant false in place of a single bit lookup. -/
inductive BitScript (n : ℕ) where
  | clear
  | read (S : Finset (Fin n))
  | zero (p : CursorMap n)
  | nonzero (p : CursorMap n)
  | invert (a : BitScript n)
  | emit (a : BitScript n)
  | conj (a b : BitScript n)
  | disj (a b : BitScript n)
  | window {m : ℕ} (offset : ℕ) (S : Finset (Fin m))
  | portion {N : ℕ} (j : ℕ) (fits : n*j+n ≤ N) (S : Finset (Fin N))

namespace BitScript

def getWindow {m : ℕ} (offset : ℕ) (S : Finset (Fin m)) (i : Fin n) : Bool :=
  let k := i.val - offset
  if h : offset ≤ i.val ∧ k < m then decide (⟨k,h.2⟩ ∈ S) else false

def run (i : Fin n) : BitScript n → Result Bool
  | .clear => ⟨false,pass1⟩
  | .read S => ⟨decide (i ∈ S),fetch1⟩
  | .zero p => ⟨decide (p i = 0),fetch1+test1⟩
  | .nonzero p => ⟨decide (p i ≠ 0),fetch1+test1⟩
  | .invert a =>
    let x := run i a
    ⟨!x.value,x.cost+test1⟩
  | .emit a =>
    let x := run i a
    ⟨x.value,x.cost+pass1⟩
  | .conj a b =>
    let x := run i a
    let y := run i b
    ⟨x.value && y.value,x.cost+y.cost+test1⟩
  | .disj a b =>
    let x := run i a
    let y := run i b
    ⟨x.value || y.value,x.cost+y.cost+test1⟩
  | .window offset S =>
    ⟨getWindow offset S i,fetch1+arith1+test1+test1+test1+fetch1⟩
  | .portion j fits S =>
    let k := n*j+i.val
    have h : k < _ := lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) fits
    ⟨decide (⟨k,h⟩ ∈ S),fetch1+arith1+arith1+fetch1⟩

/-- Counting lemma for one pass, used only to prove the exact cost. -/
def size : BitScript n → ℕ
  | .clear | .read _ => 1
  | .zero _ | .nonzero _ => 2
  | .invert a | .emit a => size a + 1
  | .conj a b | .disj a b => size a + size b + 1
  | .window .. => 6
  | .portion .. => 4

theorem duration (a : BitScript n) (i : Fin n) : (a.run i).cost = a.size := by
  induction a <;> simp [run, size, *, test1, pass1, fetch1, arith1]

end BitScript

/-- The finite set is the mathematical interpretation of the written bits.
The body and its observation both come from the same cell program. -/
def bits (p : BitScript n) : Result (Finset (Fin n)) :=
  let y := tabulate (Bound.given n) (fun i => p.run i)
  ⟨univ.filter (fun i => y.value i),y.cost⟩

theorem bits_sweep (p : BitScript n) :
    bits p = ⟨univ.filter (fun i => (p.run i).value),MM.loopCost n p.size⟩ := by
  have e : (fun i => p.run i) = (fun i => Result.mk (p.run i).value p.size) := by
    funext i
    rw [← p.duration i]
  unfold bits
  rw [e,MM.tabulate_uniform (Bound.given n) (fun i => (p.run i).value)]


def eraseMany (S T : Finset (Fin n)) :=
  bits (.conj (.read S) (.invert (.read T)))

theorem erase_eq (S T : Finset (Fin n)) :
    eraseMany S T = ⟨S \ T,3+n*7⟩ := by
  unfold eraseMany
  rw [bits_sweep]
  refine congrArg (fun s => Result.mk s (3+n*7)) ?_
  ext;simp [BitScript.run]

def emptyBits (n : ℕ) := bits (.clear (n := n))

theorem emptyBits_eq (n : ℕ) : emptyBits n = ⟨∅,3+n*4⟩ := by
  unfold emptyBits
  rw [bits_sweep]
  refine congrArg (fun s => Result.mk s (3+n*4)) ?_
  ext;simp [BitScript.run]

structure Plan (n : ℕ) where
  D : Finset (Fin n)
  b : CursorMap n
  h : CursorMap n

structure Tentative (A : Readout n I K) (F U : Finset (Fin n)) (p : CursorMap n)
    (C : ℕ) (d : Plan n) : Prop where
  chosen : d.D ⊆ U
  lower : ∀ i, d.b i ≤ p i
  below : Below d.b
  exhausted : ∀ i ∈ d.D, d.b i = 0
  tracks : ∀ j i, A.yes (F \ d.D) j i → i.val < p j → i.val < d.b j
  limit : ∀ i, d.h i ≤ C

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
