import Rank2.Online.Ordinal
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-! A fixed enumeration of permutations for the constant-order
determinants at the leaves of the merge tree. -/
set_option autoImplicit false
namespace Rank2.Merge.Formula
open Online

def permNumber : (n : ℕ) → Equiv.Perm (Fin n) ≃ Fin n.factorial
  | 0 => Equiv.ofUnique _ (Fin 1)
  | n+1 => (Equiv.Perm.decomposeFin.trans (Equiv.prodCongr (Equiv.refl _) (permNumber n))).trans
    finProdFinEquiv

instance permuted (I : Type) [Numbered I] : Numbered (Equiv.Perm I) :=
  ⟨(Numbered.size I).factorial,(Equiv.permCongr Numbered.code).trans (permNumber _)⟩

def indices (I : Type) [Numbered I] : List I := List.ofFn Numbered.code.symm

variable {I M : Type} [Numbered I] [Fintype I]

@[to_additive total]
theorem product [CommMonoid M] (f : I → M) : ((indices I).map f).prod = ∏ i, f i := by
  rw [indices,List.map_ofFn,List.prod_ofFn]
  exact Numbered.code.symm.prod_comp f

end Rank2.Merge.Formula
