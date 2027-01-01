import UCore

/-! # Finite domains with executable linear addressing -/
open Fintype RankTwo.Interaction
set_option autoImplicit false
namespace SymbolicRank.Uniform

class Ix (I : Type) where
  size : ℕ
  equiv : I ≃ Fin size

namespace Ix

variable {I J : Type} {n : ℕ}
instance fin : Ix (Fin n) := ⟨n,Equiv.refl _⟩
instance bool : Ix Bool := ⟨2,finTwoEquiv.symm⟩
instance prod [Ix I] [Ix J] : Ix (I × J) where
  size := size I * size J
  equiv := (Equiv.prodCongr (equiv (I := I)) (equiv (I := J))).trans finProdFinEquiv
instance sum [Ix I] [Ix J] : Ix (I ⊕ J) where
  size := size I + size J
  equiv := (Equiv.sumCongr (equiv (I := I)) (equiv (I := J))).trans finSumFinEquiv

/-- List addressing is used for bounded local supports only. -/
def ofList (l : List I) [DecidableEq I] : Ix (Subtype (support l)) where
  size := l.dedup.length
  equiv := {
    toFun := fun i => ⟨l.dedup.idxOf i.val,List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr i.property)⟩
    invFun := fun j => ⟨l.dedup.get j,List.mem_dedup.mp (l.dedup.get_mem j)⟩
    left_inv := fun _ => Subtype.ext (List.idxOf_get _)
    right_inv := fun j => Fin.ext (List.get_idxOf (List.nodup_dedup l) j) }

variable (I : Type) [Ix I]

theorem size_eq [Fintype I] : size I = card I :=
  (card_fin _).symm.trans (card_congr (equiv (I := I))).symm

def list : List I := List.ofFn (equiv (I := I)).symm

theorem mem_list (i : I) : i ∈ list I := by
  simp [list]
  exact (equiv (I := I)).symm.surjective i

theorem nodup_list : (list I).Nodup :=
  List.nodup_ofFn.mpr (equiv (I := I)).symm.injective

theorem length_list [Fintype I] : (list I).length = card I := by
  rw [list,List.length_ofFn,size_eq]

end Ix
end SymbolicRank.Uniform
