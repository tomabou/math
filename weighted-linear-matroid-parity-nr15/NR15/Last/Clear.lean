import NR15.Last.Contract
import NR53.FastElimination
import NR53.ScanIds
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}

open NR53.Elim

def Captures (n l : ℕ) (X : Grid F) (p : Mem ℕ) (j : J → ℕ) :=
  l < n → ∀ a, (∀ i < n, X i (j a) = 0) ∨ ∃ k < l, p k = j a

def OnLive (l w : ℕ) (X : Grid F) (p : Mem ℕ) (j : J → ℕ) (c : J → F) :=
  ∀ i < l, p i < w → ∑ k, X i (j k) * c k = 0

theorem reduced_dot (w : ℕ) (X : Grid F) {B : Elim.Table F}
    (hj : ∀ a, j a < t) (rel : Elim.Relation n B.2 j c)
    {i : ℕ} (hi : i < n) :
    ∑ k, reduce n w t X B i (j k) * c k = ∑ k, X i (j k) * c k := by
  simp only [reduce,rectangle_in _ hi (hj _),sub_mul,Finset.sum_sub_distrib,dot,
    Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,rel _ (Fin.isLt _),mul_zero,Finset.sum_const_zero,sub_zero]

theorem zero_in_reduce (hw : w ≤ t) {B : Elim.Table F} (q : Same n t X B.2)
    {a : ℕ} (ha : a < w) (h : ∀ i < n+n, X i a = 0) :
    ∀ i < n, reduce n w t (lower n t X) B i a = 0 := by
  have b := q.zero (ha.trans_le hw) (fun i hi => h i (by omega))
  intro i hi
  rw [reduce,rectangle_in _ hi (ha.trans_le hw),lower,rectangle_in _ hi (ha.trans_le hw),
    h (n+i) (by omega)]
  simp [dot,b _ (Fin.isLt _)]

theorem split_captures {B D : Elim.Table F} (hw : w ≤ t) (hj : ∀ a, j a < w)
    (q : Same n t X B.2) (b : Reduced n w B)
    (h : Captures (n+n) l X (unite n w t B D).1 j) :
    Captures n (min l n) X B.1 j ∧
    Captures n (l-n) (reduce n w t (lower n t X) B) D.1 j := by
  have top (i : ℕ) (hi : i < n) : (unite n w t B D).1 i = B.1 i :=
    (stack_top _ D hi t).1
  constructor
  · intro hl a
    rcases h (by omega) a with z|⟨i,hi,e⟩
    · exact Or.inl fun i hi => z i (by omega)
    · exact Or.inr ⟨i,by omega,(top i (by omega)).symm.trans e⟩
  · intro hl a
    rcases h (by omega) a with z|⟨i,hi,e⟩
    · exact Or.inl (zero_in_reduce hw q (hj a) z)
    · by_cases x : i < n
      · have eq := (top i x).symm.trans e
        left
        rw [← eq]
        exact reduce_kills _ hw b x (eq.symm ▸ hj a)
      · have qi : i-n < n := by omega
        have u : (unite n w t B D).1 (n+(i-n)) = D.1 (i-n) :=
          (stack_bottom _ D qi t).1
        rw [Nat.add_sub_of_le (by omega)] at u
        exact Or.inr ⟨i-n,by omega,u.symm.trans e⟩


end NR15.Last
