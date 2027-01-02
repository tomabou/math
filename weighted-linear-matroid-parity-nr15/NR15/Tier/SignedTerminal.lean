import NR15.Tier.ShiftOrder
import NR15.Chart.Quotient
import NR15.Chart.Graph
import NR15.Digit.Stage
import NR15.Tier.Price
import NR15.Tier.Principal
import NR15.Tier.Sparse

/-! Interface to the signed all-tests terminal. The ordinary graph
is part of the correctness statement. Program inputs consist of
the initial compact instance, its carry and the test column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.SignedTerminal
open NR53 NR53.Phase NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F]

def trial (p : ℕ) (d : Mem F) (i : Chart.Axis p) := d (2*i.1.val + leg i.2)
def region {p : ℕ} (V : Selection p) : Set (Option (Chart.Axis p)) :=
  insert none (some '' {i : Chart.Axis p | i.1 ∈ V})

structure Test (F : Type) [Field F] [DecidableEq F] where
  x : Input F
  v : Carry F
  d : Mem F
  pos : 0 < x.rows
  valid : Invariant x v
  recorded : Recorded x v
  unique : ∀ K, CompletePairs x.matrix K → K ≠ x.decode v.1 →
    cost (currentCost x v) (x.decode v.1) < cost (currentCost x v) K
  C : Chart.Form F x.pairs
  alt : Alt C
  same : ∀ i k, (i.1 ∈ x.decode v.1 ↔ k.1 ∈ x.decode v.1) → C i k = 0
  represents : Chart.Represents x.matrix (x.decode v.1) C
  mono : ∃ b : Bool, ∀ i, trial x.pairs d i ≠ 0 → (i.1 ∈ x.decode v.1 ↔ b = true)

abbrev Output := ℕ × Mem Ids
def labels (p : ℕ) (y : Output) (i : Fin y.1) := Sparse.touched p (y.2 i.val)

namespace Test
variable (t : Test F)

abbrev J := t.x.decode t.v.1
abbrev w := currentCost t.x t.v
abbrev f := trial t.x.pairs t.d
abbrev input := ((t.x,t.v),t.d)
abbrev options := Selection t.x.pairs
abbrev vectors := Option (Chart.Axis t.x.pairs) → F
def check (V : t.options) := padded (border t.C t.f) (region V)
def bill (σ : ℝ) (k : ℕ) := Digit.rate σ k t.x.rows t.x.pairs

structure Correct (y : Output) : Prop where
  small : ∀ i : Fin y.1, (y.2 i.val).1 ≤ 2*t.x.rows + 2
  inj : Function.Injective (labels t.x.pairs y)
  order : ∃ (key : t.options → ℤ) (T : t.options → t.vectors),
    Exterior.Price key ∧
    (∀ V U, key V < key U → cost t.w (t.J ∆ V) ≤ cost t.w (t.J ∆ U)) ∧
    (∀ V, Response F (t.check V) (T V)) ∧
    Set.range (labels t.x.pairs y) = greedy F T key

end Test

/-- Keep numerical access to the initial compact certificate. The digit
run tracks the test column through every subsequent change of basis. -/
structure Job (F : Type) [Field F] [DecidableEq F] where
  t : Shift.Task F
  d : Mem F
  C : Chart.Form F t.x.pairs
  unique : t.Unique
  alt : Alt C
  same : ∀ i k, (i.1 ∈ t.seed ↔ k.1 ∈ t.seed) → C i k = 0
  represents : Chart.Represents t.x.matrix t.seed C
  mono : ∃ b : Bool, ∀ i, trial t.x.pairs d i ≠ 0 → (i.1 ∈ t.seed ↔ b = true)
  initial : Chart.Quotient (physical t.x t.a) t.seed C

variable {σ : ℝ}
namespace Job
variable (j : Job F)
abbrev input := (j.t.input,j.d)

theorem stable (s : Digit.Passes F σ) : (j.t.result s).1.decode (j.t.result s).2.1 = j.t.seed :=
  j.t.fixed s j.unique

def test (s : Digit.Passes F σ) : Test F where
  x := (j.t.result s).1
  v := (j.t.result s).2
  d := j.d
  pos := j.t.pos
  valid := (j.t.valid s).1
  recorded := (j.t.valid s).2
  unique := by
    rw [j.stable s]
    exact fun _ b q => j.t.remains s j.unique b q
  C := j.C
  alt := j.alt
  same := by rw [j.stable s];exact j.same
  represents := by rw [j.stable s];exact j.represents
  mono := by rw [j.stable s];exact j.mono

end Job

structure Solver (s : Digit.Passes F σ) where
  degree : ℕ
  run : Job F → Output
  spec : ∀ j : Job F, (j.test s).Correct (run j)
  cost : Paced F Job.input run (fun j => (j.test s).bill σ degree)
    (fun j => Digit.lag s.delay j.t.x.rows j.t.x.pairs)

end NR15.Tier.SignedTerminal
