import Rank2.OnlineFrame.Search
import Rank2.Online.Ordinal
import Rank2.OnlineLocal.Range
import Rank2.Online.Branch

/-! Mixed radix traversal with holes in either digit.
The rank map used to produce each digit need not fill all ambient keys. -/
set_option autoImplicit false
namespace Rank2.OnlineFrame
open Forest Online Address Numbered OnlineLocal
variable {I J : Type} [Numbered I] [Numbered J] [Address I] [Address J]

class Ranked (I : Type) [Numbered I] [Address I] : Prop where
  less : ∀ {i j : I}, (code i).val < (code j).val → key i < key j

namespace Ranked
instance (n : ℕ) : Ranked (Fin n) := ⟨fun h => h⟩
instance : Ranked Unit := ⟨by intro i j;cases i;cases j;exact fun h => False.elim (lt_irrefl _ h)⟩

instance [Ranked I] [Ranked J] : Ranked (I × J) where
  less := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    change (finProdFinEquiv (code i, code j)).val <
      (finProdFinEquiv (code k, code l)).val at h
    rw [finProdFinEquiv_apply_val,finProdFinEquiv_apply_val] at h
    dsimp only at h
    rcases lt_trichotomy (code i).val (code k).val with e|e|e
    · exact mul_mono (less e) j l
    · have q : i = k := code.injective (Fin.ext e)
      subst k
      exact Nat.add_lt_add_left (less (Nat.lt_of_add_lt_add_right h)) _
    · have a := Nat.mul_le_mul_left (size J) e
      rw [Nat.mul_succ] at a
      have b := (code l).isLt
      omega

instance [Ranked I] [Ranked J] : Ranked (I ⊕ J) where
  less := by
    rintro (i|i) (j|j) h
    · exact less (i:=i) (j:=j) h
    · exact (Address.lt i).trans_le (Nat.le_add_right _ (key j))
    · change size I + (code i).val < (code j).val at h
      have := (code j).isLt
      omega
    · change size I + (code i).val < size I + (code j).val at h
      exact Nat.add_lt_add_left (less (Nat.lt_of_add_lt_add_left h)) _

theorem listed (I : Type) [Address I] [Numbered I] [Ranked I] [Fintype I] :
    List.ofFn (code (I:=I)).symm = ordered Finset.univ := by
  let f := (code (I:=I)).symm
  have h : (List.ofFn f).Pairwise before := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn,before,f]
    exact (less (by simp only [Equiv.apply_symm_apply]; exact hij)).le
  apply List.Perm.eq_of_pairwise' h ((pairwise_ordered _).imp (fun ht => ht.le))
  apply List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr f.injective) (nodup_ordered _) |>.mpr
  exact fun i => iff_of_true (List.mem_ofFn.mpr (f.surjective i)) (by simp)
end Ranked

/-- Only the keys strictly preceding the first hit and the hit itself are visited. -/
@[macro_inline] def sorted [Ranked I] [Fintype I] {A B : Wire} {c a b : ℕ}
    {t : I → Code A Flag} {k : Option I → Code A B}
    (e : ∀ i, EC (t i) c a) (f : ∀ i, EC (k i) c b) (hc : a+b+1 ≤ c) :
    EC (Branch.sorted t k) c b := by
  let z := (code (I:=I)).symm
  rw [Branch.sorted,← Ranked.listed,← suffix_all]
  refine spanLoop z (P:=fun l => EC (Branch.first t k l) c b)
    (fun _ => f none) (fun i l ih => ?_) _ le_rfl
  exact (EC.cond (e i) (fun _ => f (some i)) (fun _ => ih ()) (by omega)).mono le_rfl
    (Nat.zero_le b)
end Rank2.OnlineFrame
