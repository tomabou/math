import Rank2.Online.Ordinal
import Rank2.OnlineLocal.Range
import Rank2.OnlineLocal.Compose
import Rank2.Large.Test

/-! Stop at the first hit even in a multi-index range. We compare
the direct mixed-radix numbering to the specified ordered list and
then generate only the visited prefix by the range loop. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Online.Address Online.Numbered Large
variable {I J : Type} [Address I] [Address J] [Numbered I] [Numbered J]
  {W : Wire} {c a : ℕ}

/-- The ordinal number is the same as the ordered dictionary key. -/
class InOrder (I : Type) [Address I] [Numbered I] : Prop where
  size_eq : span I = size I
  code_eq : ∀ i : I, key i = (code i).val

namespace InOrder
instance (n : ℕ) : InOrder (Fin n) := ⟨rfl,fun _ => rfl⟩
instance : InOrder Unit := ⟨rfl,by intro i;cases i;rfl⟩
instance [InOrder I] [InOrder J] : InOrder (I × J) where
  size_eq := by
    change span J * span I = size I * size J
    rw [size_eq (I:=I),size_eq (I:=J),Nat.mul_comm]
  code_eq i := by
    change span J * key i.1 + key i.2 = (finProdFinEquiv (code i.1,code i.2)).val
    rw [size_eq (I:=J),code_eq,code_eq,finProdFinEquiv_apply_val,Nat.add_comm]

theorem key_at [InOrder I] (i : Fin (size I)) : key (code (I:=I) |>.symm i) = i.val := by
  rw [code_eq,Equiv.apply_symm_apply]

theorem listed (I : Type) [Address I] [Numbered I] [InOrder I] [Fintype I] :
    List.ofFn (code (I:=I)).symm = ordered Finset.univ := by
  let f := (code (I:=I)).symm
  have h : (List.ofFn f).Pairwise before := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn,before,f,key_at]
    exact hij.le
  apply List.Perm.eq_of_pairwise' h ((pairwise_ordered _).imp (fun ht => ht.le))
  apply List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr f.injective) (nodup_ordered _) |>.mpr
  exact fun i => iff_of_true (List.mem_ofFn.mpr (f.surjective i)) (by simp)

end InOrder

@[macro_inline] def seek [InOrder I] [Fintype I] {p : I → Code W Flag}
    (f : ∀ i, EC (p i) c a) (hc : a+16 ≤ c) :
    EF (Flow.seek p (ordered Finset.univ)) c 1 := by
  let z := (code (I:=I)).symm
  refine (spanLoop z (P:=fun l => EF (Flow.seek p l) c 1)
    (fun _ => EF.ret none)
    (fun i l ih => ?_) _ le_rfl).relabel (by rw [suffix_all,InOrder.listed])
  exact (EF'.test (view:=id) (f i) (fun _ => EF.ret (some i)) (fun _ => ih ())
    (by omega)).pad

end Rank2.OnlineLocal
