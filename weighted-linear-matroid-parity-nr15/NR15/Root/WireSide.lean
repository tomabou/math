import NR15.Root.Wires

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

/-- Physical heavy-arm name maps to the exception bit, output number,
correction wire and multiplier. -/
abbrev Principal (F : Type) := Bool × ℕ × ℕ × F
abbrev Side (F : Type) :=
  (Code F × Code F) × Mem (Principal F) × DNS.Stack × DNS.Stack
abbrev Flagged (F : Type) := Result F × Side F × Mem DNS.Stack
def info (y : Flagged F) := y.2.1.2.1
def exceptions (y : Flagged F) := y.2.1.2.2.1
def outside (y : Flagged F) := y.2.1.2.2.2
def arms (y : Flagged F) := y.2.2
def plain (y : Flagged F) : Schedule F := (y.2.1.1.1,(complete y.1).2)
def dense (y : Flagged F) : Schedule F := (y.2.1.1.2,(complete y.1).2)

def unit (y : Flagged F) (i : ℕ) := (info y i).2.1
def odd (y : Flagged F) (i : ℕ) := (info y i).1
def pointer (y : Flagged F) (i : ℕ) := (info y i).2.2.1
def factor (y : Flagged F) (i : ℕ) := (info y i).2.2.2

def residual (e : I → ℕ) (H : Finset I) (y : Flagged F) :=
  (range (len y.1)) \ (H.filter fun i => !(odd y (e i))).image (unit y ∘ e)

def inScope (e : I → ℕ) (H : Finset I) (y : Flagged F) :=
  {i | i ∉ H ∨ odd y (e i) = true}
def touched (h : I → I) (T : Finset I) :=
  T.filter fun j => h j ≠ j

structure Reach (e : I → ℕ) (h : I → I) (w : Sequence I F) (y : Flagged F) : Prop where
  support : ∀ j (m : j < w.length), DNS.Stack.Lists (arms y j) ((touched h w[j].2).image e)

def Calculates (e : I → ℕ) (inputs : Set I) (x : I → F) (s : Code F) (k : ℕ) :=
  ∀ m : Mem F, ∀ g : I → F, (∀ i ∈ inputs, m (e i) = g i) →
    evaluate s m k = g ⬝ᵥ x

structure Small (e : I → ℕ) (χ : I → Bool) (H : Finset I)
    (a : ℕ) (w : Sequence I F) (y : Flagged F) (q : I → I → F) : Prop where
  extra : DNS.Stack.Lists (exceptions y) ((H.filter fun i => odd y (e i)).image e)
  other : DNS.Stack.Lists (outside y) (residual e H y)
  all : Computes e (inScope e H y) (residual e H y : Set ℕ) w (plain y)
  black : Computes e (inScope e H y ∩ {i | χ i = true})
    {j | j ∈ residual e H y ∧ palette y.1 j = true} w (dense y)
  total : Bounded a (next y.1) (plain y)
  tiny : Bounded a (next y.1) (dense y)
  add : ∀ i ∈ H, odd y (e i) = false → factor y (e i) ≠ 0 →
    Calculates e (inScope e H y) (q i) (plain y).1 (pointer y (e i))
  dark : ∀ i ∈ H, odd y (e i) = false → factor y (e i) ≠ 0 → χ i = true →
    Calculates e (inScope e H y ∩ {j | χ j = true}) (q i) (dense y).1 (pointer y (e i))

end Wires

end NR15.Root.Flag
