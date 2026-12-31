import NR53.Uncovered

/-! P.1.1 and W.2. Prices below have the convention λ = −a. Required
columns are already paired with their private units. An ordinary weak
certificate needs only the 2-row inequalities and oddness. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p}
  {D : Prices r e} {x y : Fin r} {S T : Selection r} {w v : Fin p → ℤ}

namespace Prices

def dist (D : Prices r e) (x y : Fin r) : ℤ := D.between {x} {y}

theorem edge (D : Prices r e) (x y : Fin r) :
    D.dist x y = ∑ i, if (x ∈ D.side i ↔ y ∈ D.side i) then 0 else (D.len i : ℤ) := by
  unfold dist between
  apply sum_congr rfl
  intro i _
  have eq (x : Fin r) : parity {x} (D.side i) = if x ∈ D.side i then 1 else 0 := by
    by_cases h : x ∈ D.side i <;> simp [parity,h]
  by_cases a : x ∈ D.side i <;> by_cases b : y ∈ D.side i <;> simp [crosses,eq,a,b]

theorem dist_pair (D : Prices r e) (h : T ⊆ S) (st : S \ T = {x,y}) (ne : x ≠ y) :
    D.between S T = D.dist x y := by
  rw [between_sub D h,st,edge]
  apply sum_congr rfl
  intro i _
  have hp : ({x,y} ∩ D.side i).card =
      (if x ∈ D.side i then 1 else 0) + (if y ∈ D.side i then 1 else 0) := by
    rw [← filter_mem_eq_inter,card_filter,sum_insert (by simpa using ne),sum_singleton]
  unfold parity
  rw [hp]
  by_cases a : x ∈ D.side i <;> by_cases b : y ∈ D.side i <;> simp [a,b]

theorem triangle (D : Prices r e) (S T U : Selection r) :
    D.between S U ≤ D.between S T + D.between T U := by
  unfold between
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold crosses
  split_ifs <;> omega

theorem dist_triangle (D : Prices r e) (x y z : Fin r) :
    D.dist x z ≤ D.dist x y + D.dist y z := D.triangle _ _ _

theorem dist_comm (D : Prices r e) (x y : Fin r) : D.dist x y = D.dist y x := by
  unfold dist between
  apply sum_congr rfl
  intro i _
  rw [crosses,crosses]
  split_ifs <;> omega

@[simp] theorem dist_self (D : Prices r e) (x : Fin r) : D.dist x x = 0 :=
  between_self _ _

end Prices

structure Weak (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e) : Prop where
  odd : D.oddSides univ
  localBound : ∀ i x y, minor2 A i x y ≠ 0 →
    D.price x + D.price y + D.dist x y ≤ w i

namespace Weak

theorem mono (h : Weak A w D) (g : ∀ i, w i ≤ v i) : Weak A v D :=
  ⟨h.odd,fun i x y ne => (h.localBound i x y ne).trans (g i)⟩

theorem start (h : Weak A w D) : Feasible A w D ∅ univ := by
  apply local_to_global (completed_empty A) h.odd
  intro K T sub y width
  have g : (univ \ T).card + T.card = r := by
    simpa using card_sdiff_add_card_eq_card sub
  have a := y.2
  rcases width with e|e
  · have eq : K = ∅ := card_eq_zero.mp (by omega)
    have et : T = univ := eq_univ_of_card T (by rw [Fintype.card_fin]; omega)
    rw [eq,et,Prices.between_self,slack,sub_self]
  · obtain ⟨j,rfl⟩ := card_eq_one.mp (by omega : K.card = 1)
    obtain ⟨x,z,ne,hxz⟩ := card_eq_two.mp e
    have le := h.localBound j x z (pair_regular hxz y)
    rw [slack_formula sub,hxz,D.dist_pair sub hxz ne]
    simp only [cost,sum_singleton,sum_empty,sum_insert (show x ∉ ({z} : Selection r) by simpa using ne)]
    omega

def lower (D : Prices r e) := cost D.price univ + D.total

theorem bound (h : Weak A w D) {K : Selection p} (y : CompletePairs A K) :
    lower D ≤ cost w K := by
  simpa [potential,lower,cost] using h.start.bound (full_iff_pairs.mpr y)

end Weak
end NR53
