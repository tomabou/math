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


/-- The order of the blocks of arms. Equal priority identifies one star. -/
def StarOrder (h : I → I) (ι : I → ℕ) := ∀ i j, ι i = ι j ↔ h i = h j

/-- Compare at the last star with different choices. An unused star ranks
below every arm. Within one star compare the prescribed arm ranks. -/
def Higher (h : I → I) (ρ ι : I → ℕ) (S T : Finset I) :=
  ∀ i ∈ S, i ∈ T ∨ ∃ j ∈ T, (h i = h j ∧ ρ i < ρ j) ∨ (j ∉ S ∧ ι i < ι j)

/-- The ordered realization guarantee with a fixed global lexicographic
order, uniformly over all tests. -/
structure Highest (h : I → I) (ρ ι : I → ℕ) (R : Menu I F) (A : Sequence I F) : Prop where
  order : StarOrder h ι
  ordered : Ordered h ρ R A
  forward : ∀ P v D, A = P ++ v :: D → ∀ a, Lost a P → a ⬝ᵥ v.1 ≠ 0 →
    ∀ T, Higher h ρ ι v.2 T → Won R a T → T = v.2

def LexNormal (K : Matrix I I F) (h : I → I) (S : Finset I) (f : I → F)
    (ρ : I → ℕ) (A : Sequence I F) :=
  ∃ ι, Highest h ρ ι (Realizes K h S f) A

end NR15.Root.Flag
