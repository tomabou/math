import NR15.Sweep.Choice

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}

/-- Targets, simultaneous probes, number of shears, and the block allowance.
Only scalar coefficients, pivot indices and prices are stored. -/
abbrev Chart (F : Type) :=
  ((ℕ × ℕ) × ℕ × ℕ) × (Mem ℕ × Grid F) × (Mem ℤ × Mem (ℤ × ℤ)) × Grid F
def size (x : Chart F) := x.1.1.1
def cols (x : Chart F) := x.1.1.2
def len (x : Chart F) := x.1.2.1
def limit (x : Chart F) := x.1.2.2
def tip (x : Chart F) := x.2.1.1
def coef (x : Chart F) := x.2.1.2
def key (x : Chart F) := x.2.2.1.1
def bands (x : Chart F) := x.2.2.1.2
def old (x : Chart F) := x.2.2.2

def hit (e : ℤ × ℤ) (q : ℤ) := decide (e.1 ≤ q) && decide (q ≤ e.2)
def load (x : Chart F) (q : ℤ) :=
  NR53.Windows.group (len x) (fun t => hit (bands x t) q)

def move (x : Chart F) (t : ℕ) (A : Grid F) : Grid F :=
  fun i j => A i j + coef x i t * A (tip x t) j

def step (x : Chart F) := scan (old x) (move x)
def prev (x : Chart F) (i : ℕ) :=
  scan 0 (fun t b => if tip x t = i then t+1 else b)

structure Regular (x : Chart F) : Prop where
  inside : ∀ t < len x, tip x t < size x
  diag : ∀ t < len x, coef x (tip x t) t = 0

/-- Prices after subtracting the common translation. Only the pivot
can change its adjusted price in a single transition. -/
structure Marks (x : Chart F) (q : Grid ℤ) : Prop where
  init : ∀ i < size x, q 0 i = key x i
  fixed : ∀ t < len x, ∀ i < size x, tip x t ≠ i → q (t+1) i = q t i
  support : ∀ t < len x, ∀ i < size x, coef x i t ≠ 0 → hit (bands x t) (q t i)

structure Ready (x : Chart F) (n c p : ℕ) : Prop extends Regular x where
  prices : ∃ q, Marks x q
  depth : ∀ q, #(load x q) ≤ c+p
  pos : 0 < limit x
  inner : len x ≤ limit x
  width : min (cols x) (size x) ≤ limit x * limit x
  horizontal : cols x ≤ n
  vertical : size x ≤ n

variable {x : Chart F} {q : Grid ℤ}

theorem prev_spec (x : Chart F) (i t : ℕ) : prev x i t ≤ t ∧
    (∀ b, prev x i t = b+1 → tip x b = i) ∧
    ∀ u, prev x i t ≤ u → u < t → tip x u ≠ i := by
  induction t with
  | zero => simp [prev,scan]
  | succ t ih =>
    change (if tip x t = i then t+1 else prev x i t) ≤ t+1 ∧
      (∀ b, (if tip x t = i then t+1 else prev x i t) = b+1 → _) ∧
      ∀ u, (if tip x t = i then t+1 else prev x i t) ≤ u → _ → _
    split
    · rename_i e; simp [e]; omega
    · refine ⟨ih.1.trans (Nat.le_succ _),ih.2.1,fun u a b => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with e|e
      · subst u; assumption
      · exact ih.2.2 _ a e


end NR15.Shear
