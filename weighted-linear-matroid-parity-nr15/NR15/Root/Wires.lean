import NR15.Root.OrderedTrial

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Wires
open NR15.Run

/-- (Destination, first input, second input, multiplier). -/
abbrev Gate (F : Type) := ℕ × ℕ × ℕ × F
abbrev Code (F : Type) := ℕ × Mem (Gate F)
abbrev Schedule (F : Type) := Code F × Mem ℕ

def write (m : Mem F) (t : Gate F) :=
  store m t.1 (m t.2.1 - t.2.2.2 * m t.2.2.1)
def evaluate (x : Code F) (m : Mem F) :=
  NR53.scan m (fun i y => write y (x.2 i)) x.1

theorem paid_evaluate {J : Type} {a : J → Code F × Mem F} {T : J → ℝ}
    (u : Budget T) (t : ∀ i, ((a i).1.1:ℝ) ≤ T i) :
    Paid F a (fun i => evaluate (a i).1 (a i).2) T := by
  let h := fun z : ((Code F × Mem F) × ℕ) × Mem F => write z.2 (z.1.1.1.2 z.1.2)
  exact DNS.payScan Fixed.var.fst.fst Fixed.var.snd
    (show Fixed F h by unfold h; circuit) u t

/-- A restricted evaluation only promises the designated outputs.
Memory away from the requested inputs can be arbitrary. -/
def Computes (e : I → ℕ) (inputs : Set I) (outputs : Set ℕ)
    (w : Sequence I F) (s : Schedule F) :=
  ∀ m : Mem F, ∀ g : I → F, (∀ i ∈ inputs, m (e i) = g i) →
    ∀ j (h : j < w.length), j ∈ outputs → evaluate s.1 m (s.2 j) = g ⬝ᵥ w[j].1

def Bounded (a b : ℕ) (s : Schedule F) :=
  ∀ k < s.1.1, a ≤ (s.1.2 k).1 ∧ (s.1.2 k).1 < b

/-- Full and black-only circuits share the same output names. -/
abbrev Result (F : Type) :=
  (Schedule F × Code F) × (ℕ × Mem Bool × Mem ℤ) × DNS.Stack × ℕ
def complete (y : Result F) := y.1.1
def restricted (y : Result F) : Schedule F := (y.1.2,y.1.1.2)
def len (y : Result F) := y.2.1.1
def palette (y : Result F) := y.2.1.2.1
def rates (y : Result F) := y.2.1.2.2
def black (y : Result F) := y.2.2.1
def next (y : Result F) := y.2.2.2

def Mono (χ : I → Bool) (c : Bool) (x : I → F) := ∀ i, x i ≠ 0 → χ i = c
def Priced (price : I → ℤ) (z : ℤ) (x : I → F) := ∀ i, x i ≠ 0 → price i = z

structure Correct (e : I → ℕ) (χ : I → Bool) (price : I → ℤ)
    (a : ℕ) (w : Sequence I F) (y : Result F) : Prop where
  size : len y = w.length
  color : ∀ j (h : j < w.length), Mono χ (palette y j) w[j].1
  cost : ∀ j (h : j < w.length), Priced price (rates y j) w[j].1
  indices : DNS.Stack.Lists (black y) ((range (len y)).filter fun j => palette y j)
  full : Computes e Set.univ Set.univ w (complete y)
  dark : Computes e {i | χ i = true} {j | palette y j = true} w (restricted y)
  total : Bounded a (next y) (complete y)
  tiny : Bounded a (next y) (restricted y)
  le : a ≤ next y

end Wires

end NR15.Root.Flag
