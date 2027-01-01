import FastLDMI.Blocking.Rectangle

/-! A nonsingular two-by-two minor can be reduced by two genuine
coordinate pivots. Either first row may supply the first scalar pivot. -/

namespace FastLDMI.Blocking.Root
open LDMI Sum Finset

variable {K X Y : Type} [Field K] {A : X → Y → K} {e f : X} {p q : Y}

theorem lower_scaled (h : A e p ≠ 0) (u : X) (j : Y) :
    lower A e p u j * A e p = minor A e u p j := by
  simp only [lower,minor,cross,pairAt]
  field_simp

theorem lower_ne (h : A e p ≠ 0) : lower A e p f q ≠ 0 ↔ minor A e f p q ≠ 0 := by
  rw [← lower_scaled h]
  exact (mul_ne_zero_iff.trans (and_iff_left h)).symm

theorem lower_twice (h : A e p ≠ 0) (d : minor A e f p q ≠ 0) :
    lower (lower A e p) f q = reduce A e f p q := by
  have hq := (lower_ne h).mpr d
  funext u j
  apply mul_right_cancel₀ hq
  rw [lower,sub_mul,mul_right_comm (_ / _) _ (lower A e p f q),div_mul_cancel₀ _ hq]
  apply mul_right_cancel₀ h
  rw [mul_assoc (reduce A e f p q u j),lower_scaled h,reduce_mul d]
  simp only [lower,minor,cross,pairAt]
  field_simp
  ring

theorem reduce_reverse (A : X → Y → K) (e f : X) (p q : Y) :
    reduce A f e p q = reduce A e f p q := by
  funext i j
  have r (x y) : minor A y x p q = -minor A x y p q := cross_rev _ _
  rw [reduce,reduce,alpha,beta,alpha,beta,r e f,r e i,r i f,neg_div_neg_eq,neg_div_neg_eq]
  ring

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {S : Finset X} {T : Finset Y}

private theorem square_direct (ef : e ≠ f) (pq : p ≠ q) (h : A e p ≠ 0) :
    Square A {e,f} {p,q} ↔ minor A e f p q ≠ 0 := by
  rw [square_lower h (by simpa) (by simpa),square_one,lower_ne h]

theorem square_two (ef : e ≠ f) (pq : p ≠ q) :
    Square A {e,f} {p,q} ↔ minor A e f p q ≠ 0 := by
  by_cases h : A e p ≠ 0
  · exact square_direct ef pq h
  by_cases g : A f p ≠ 0
  · rw [Finset.pair_comm e f,square_direct ef.symm pq g]
    exact ⟨cross_swap,cross_swap⟩
  constructor
  · intro z
    obtain ⟨j,hj,edge⟩ := Reg.row z (rect_alt A) (show inr p ∈ _ from by simp)
    cases j with
    | inr j => exact (edge rfl).elim
    | inl i =>
      simp at hj
      rcases hj with rfl|rfl <;> simp [Edge,rect,not_ne_iff.mp h,not_ne_iff.mp g] at edge
  · intro d
    exact ((minor_col d).elim h g).elim

private theorem direct (ef : e ≠ f) (pq : p ≠ q) (d : minor A e f p q ≠ 0)
    (h : A e p ≠ 0) (he : e ∉ S) (hf : f ∉ S) (hp : p ∉ T) (hq : q ∉ T) :
    Square A (insert e (insert f S)) (insert p (insert q T)) ↔
      Square (reduce A e f p q) S T := by
  rw [square_lower h (by simp [ef,he]) (by simp [pq,hp]),square_lower ((lower_ne h).mpr d) hf hq,
    lower_twice h d]

theorem square_reduce (d : minor A e f p q ≠ 0)
    (he : e ∉ S) (hf : f ∉ S) (hp : p ∉ T) (hq : q ∉ T) :
    Square A (insert e (insert f S)) (insert p (insert q T)) ↔
      Square (reduce A e f p q) S T := by
  have ef : e ≠ f := by rintro rfl; exact d (cross_self _)
  have pq : p ≠ q := by rintro rfl; exact d (minor_eq _ _ _ _)
  rcases minor_col d with h|h
  · exact direct ef pq d h he hf hp hq
  · rw [Finset.insert_comm e f,direct ef.symm pq (show minor A f e p q ≠ 0 from cross_swap d)
        h hf he hp hq,reduce_reverse]

end FastLDMI.Blocking.Root
