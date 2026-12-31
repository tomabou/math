import Rank2.Online.Address
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Dense addresses with a decoder requiring no search. The cardinality
of the index type is available by the same fixed-shape arithmetic.
Unlike the general order key, these operations are only needed on full
ranges, never on an arbitrary subset. -/
set_option autoImplicit false
namespace Rank2.Online

class Numbered (I : Type) where
  size : ℕ
  code : I ≃ Fin size

namespace Numbered
variable {I J : Type} [Numbered I] [Numbered J]

instance fin (n : ℕ) : Numbered (Fin n) := ⟨n,Equiv.refl _⟩
instance : Numbered Unit := ⟨1,finOneEquiv.symm⟩
instance : Numbered Bool := ⟨2,finTwoEquiv.symm⟩
instance option : Numbered (Option I) :=
  ⟨size I+1,(Equiv.optionCongr code).trans (finSuccEquiv _).symm⟩
instance prod : Numbered (I × J) :=
  ⟨size I*size J,(Equiv.prodCongr code code).trans finProdFinEquiv⟩
instance sum : Numbered (I ⊕ J) :=
  ⟨size I+size J,(Equiv.sumCongr code code).trans finSumFinEquiv⟩

theorem size_card [Fintype I] : size I = Fintype.card I :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr code.symm)

@[macro_inline] def ordinal (I : Type) [Numbered I] [Fintype I] : I ≃ Fin (Fintype.card I) where
  toFun i := ⟨(code i).val,(code i).isLt.trans_eq size_card⟩
  invFun i := code.symm ⟨i.val,i.isLt.trans_eq size_card.symm⟩
  left_inv i := code.symm_apply_apply i
  right_inv i := Fin.ext (congrArg (Fin.val (n:=size I))
    ((code (I:=I)).apply_symm_apply ⟨i.val,i.isLt.trans_eq size_card.symm⟩))

def serial (x : Option I) := (code x).val

def name (I : Type) [Numbered I] (i : ℕ) : Option I :=
  if hi : i < size (Option I) then code.symm ⟨i,hi⟩ else none

theorem serial_bound [Fintype I] (x : Option I) : serial x ≤ Fintype.card I :=
  Nat.le_of_lt_succ ((code x).isLt.trans_eq (size_card.trans Fintype.card_option))

theorem name_serial (x : Option I) : name I (serial x) = x := by
  simp only [name,serial,(code x).isLt,↓reduceDIte]
  exact code.symm_apply_apply x

theorem serial_eq (x y : Option I) : serial x = serial y ↔ x=y :=
  Fin.ext_iff.symm.trans code.injective.eq_iff

end Numbered
end Rank2.Online
