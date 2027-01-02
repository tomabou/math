import NR53.Rebuild
import NR53.Stamp
import NR53.Private

/-! P.1.2. Testing a tight lower bound against a perturbation avoids
constructing a determinant term. Only a weak certificate is needed. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {r p e v : ℕ} {F : Type} [Field F]

namespace Prices
variable {D : Prices r e}

def stretch (D : Prices r e) : Prices r e :=
  ⟨fun i => 2*D.price i,D.side,fun i => 2*D.len i⟩

theorem twice (D : Prices r e) (x y : Fin r) :
    D.stretch.dist x y = 2 * D.dist x y := by
  rw [edge,edge,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [stretch,Nat.cast_mul,Nat.cast_ofNat]
  split <;> simp

theorem twice_lower (D : Prices r e) : Weak.lower D.stretch = 2 * Weak.lower D := by
  simp [Weak.lower,cost,stretch,total,mul_add,mul_sum]

def test (D : Prices r e) (P : Selection r) (E : Selection e) : Prices r e :=
  ⟨fun i => D.price i + ind P i,D.side,fun i => D.len i - ind E i⟩

theorem test_mono (D : Prices r e) (P : Selection r) (E : Selection e) (x y : Fin r) :
    (D.test P E).dist x y ≤ D.dist x y := by
  rw [edge,edge]
  apply sum_le_sum
  intro i _
  by_cases a : x ∈ D.side i ↔ y ∈ D.side i <;> simp [test,a]

theorem test_odd (a : D.oddSides univ) (P : Selection r) (E : Selection e) :
    (D.test P E).oddSides univ := by
  intro i h
  exact a i (by simp only [test] at h; omega)

theorem test_strict (P : Selection r) {E : Selection e}
    (sub : E ⊆ D.live) {x y : Fin r} {i : Fin e}
    (edgeIn : i ∈ E) (sep : ¬ (x ∈ D.side i ↔ y ∈ D.side i)) :
    (D.test P E).dist x y < D.dist x y := by
  rw [edge,edge]
  apply sum_lt_sum
  · intro j _
    by_cases a : x ∈ D.side j ↔ y ∈ D.side j <;> simp [test,a]
  · have t := mem_live.mp (sub edgeIn)
    refine ⟨i,mem_univ _,?_⟩
    simp only [test,ite_eq_right sep,ind,ite_eq_left edgeIn]
    omega

theorem test_lower (P : Selection r) {E : Selection e} (sub : E ⊆ D.live) :
    Weak.lower (D.test P E) = Weak.lower D + P.card - E.card := by
  have val (i) : ((D.len i - ind E i : ℕ) : ℤ) = (D.len i:ℤ) - ind E i := by
    apply Nat.cast_sub
    by_cases hi : i ∈ E
    · simp only [ind,ite_eq_left hi]
      exact mem_live.mp (sub hi)
    · simp [ind,hi]
  have eq {n} (S : Selection n) : ∑ i, (ind S i:ℤ) = (S.card:ℤ) := by
    rw [← Nat.cast_sum]
    unfold ind
    rw [← card_filter,filter_mem_eq_inter,univ_inter]
  simp only [test,Weak.lower,cost,total,sum_add_distrib,val,sum_sub_distrib,eq]
  omega
end Prices

/-- P are the axes of required columns. Z are their pair IDs.
Reduced means all co-located required equalities have been removed. -/
structure Cleared (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e)
    (B : Selection p) (P : Selection r) (Z : Selection p) : Prop where
  weak : Weak A w D
  basis : CompletePairs A B
  exactCost : Weak.lower D = cost w B
  one : ∀ i x y, minor2 A i x y ≠ 0 → ind P x + ind P y = ind Z i
  strict : ∀ i ∈ Z, ∀ x y, minor2 A i x y ≠ 0 → D.same x y →
    D.price x + D.price y < w i

end NR53
