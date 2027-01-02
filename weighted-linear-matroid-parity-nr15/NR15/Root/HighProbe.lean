import NR15.Root.HighLocal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Gap
variable {I K : Type} [Nonempty K]
def bounded (b : K → I → ℤ) :=
  ∀ i j, BddAbove (Set.range (fun k => |b k i - b k j|))

theorem sup_nn (b : K → I → ℤ) (a : bounded b) (i j : I) :
    0 ≤ ⨆ k, |b k i - b k j| := by
  exact (abs_nonneg _).trans (le_ciSup (a i j) (Classical.arbitrary K))

def sup (b : K → I → ℤ) (a : bounded b) : Gap I where
  val i j := ⨆ k, |b k i - b k j|
  nn := sup_nn b a
  self i := by simp
  symm i j := by simp only [abs_sub_comm (b _ i)]
  tri i j l := by
    apply ciSup_le
    intro k
    exact (abs_sub_le _ (b k j) _).trans
      (add_le_add (le_ciSup (a i j) k) (le_ciSup (a j l) k))

theorem single {b : K → I → ℤ} (a : bounded b) (i j : I) (k : K) :
    |b k i - b k j| ≤ (sup b a).val i j := le_ciSup (a i j) _

theorem upper {b : K → I → ℤ} (a : bounded b) (i j : I) (t : ℤ)
    (h : ∀ k, |b k i - b k j| ≤ t) : (sup b a).val i j ≤ t := ciSup_le h
end Gap
end NR15.Root.High
