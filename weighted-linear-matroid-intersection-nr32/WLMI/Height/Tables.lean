import WLMI.Height.Sampling

/-!
# Height estimates for initialization, padding and one local product

These local estimates are applied at initialization or inside a single
dictionary update. The projective invariant is used at update boundaries.
-/
noncomputable section
namespace WLMI.Height
open Finset Matrix WLMI.Flag WLMI.Gauss

variable {K ι κ α β : Type} [Field K] {g : Gauge K} {a b n r : ℕ}

theorem Table.transpose {A : Matrix ι α K} (h : Table g A a) : Table g Aᵀ a := by
  obtain ⟨d,hd,hs,he⟩ := h
  exact ⟨d,hd,hs,fun i j => he j i⟩

theorem Table.panels {A : Matrix ι α K} {X : Matrix ι β K}
    (h : Table g A a) (hx : Table g X b) : Table g (side A X) (a+b+g.loss) := by
  obtain ⟨d,hd,hs,he⟩ := h
  obtain ⟨t,ht,hu,hv⟩ := hx
  refine ⟨d*t,mul_ne_zero hd ht,g.times hs hu,?_⟩
  rintro i (j|k)
  · change g.short _ (d*t*A i j)
    rw [mul_right_comm]; exact g.times (he _ _) hu
  · change g.short _ (d*t*X i k)
    rw [mul_assoc]; exact g.times hs (hv _ _)

theorem Table.identity [DecidableEq ι] {A : Matrix ι α K} (h : Table g A a) :
    Table g (side A (1 : Matrix ι ι K)) a := by
  obtain ⟨d,hd,hs,he⟩ := h
  refine ⟨d,hd,hs,?_⟩
  rintro i (j|k)
  · exact he i j
  · change g.short _ (d * (1 : Matrix ι ι K) i k)
    rw [one_apply]; split
    · rw [mul_one]; exact hs
    · rw [mul_zero]; exact g.zero _

theorem Table.inverse [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K}
    (h : Table g A a) (hd : A.det ≠ 0) :
    Table g A⁻¹ (Fintype.card ι * (a+g.loss+Fintype.card ι)) := by
  have hg : num (side A (1 : Matrix ι ι K)) Sum.inl ≠ 0 := hd
  have ht : Table g (A⁻¹ * (1 : Matrix ι ι K)) _ :=
    (h.identity.frame.entries hg).select Sum.inr
  rwa [Matrix.mul_one] at ht

theorem Table.times [Fintype κ] {A : Matrix ι κ K} {X : Matrix κ α K}
    (ha : Table g A a) (hx : Table g X b) :
    Table g (A*X) (a+b+g.loss+Fintype.card κ) := by
  obtain ⟨d,hd,hs,he⟩ := ha
  obtain ⟨t,ht,hu,hv⟩ := hx
  refine ⟨d*t,mul_ne_zero hd ht,g.mono (Nat.le_add_right _ _) (g.times hs hu),?_⟩
  intro i j
  rw [Matrix.mul_apply,mul_sum,← card_univ]
  refine g.sum_bound univ ?_
  intro k _
  rw [mul_mul_mul_comm]
  exact g.times (he _ _) (hv _ _)

theorem Table.scale [Fintype α] [DecidableEq α] {A : Matrix ι α K} {x : α → K}
    (ha : Table g A a) (hx : Letters g x b) :
    Table g (A * diagonal x) (a+b+g.loss) := by
  obtain ⟨d,hd,hs,he⟩ := ha
  obtain ⟨t,ht,hu,hv⟩ := hx
  refine ⟨d*t,mul_ne_zero hd ht,g.times hs hu,?_⟩
  intro i j
  rw [mul_diagonal,mul_mul_mul_comm]
  exact g.times (he _ _) (hv _)

theorem Table.paired [DecidableEq ι] {V : Matrix ι ι K} {x : ι → K}
    (ha : Table g V a) (hx : Letters g x b) :
    Table g (Matrix.of fun i (e : Color ι) => if e.2 then V i e.1 else
      (1 : Matrix ι ι K) i e.1 - x e.1 * V i e.1) (a+b+g.loss+1) := by
  obtain ⟨d,hd,hs,he⟩ := ha
  obtain ⟨t,ht,hu,hv⟩ := hx
  have ht' := g.times hs hu
  refine ⟨d*t,mul_ne_zero hd ht,g.mono (Nat.le_succ _) ht',?_⟩
  rintro i ⟨j,_|_⟩
  · change g.short _ (d*t*((1 : Matrix ι ι K) i j - x j * V i j))
    have h₁ : g.short (a+b+g.loss) (d*t*(1 : Matrix ι ι K) i j) := by
      rw [one_apply]; split
      · rw [mul_one]; exact ht'
      · rw [mul_zero]; exact g.zero _
    rw [mul_sub,sub_eq_add_neg,mul_comm (x j),mul_mul_mul_comm]
    exact g.plus h₁ (g.neg (g.times (he _ _) (hv _)))
  · change g.short _ (d*t*V i j)
    rw [mul_right_comm]
    exact g.mono (Nat.le_succ _) (g.times (he _ _) hu)

theorem Table.resize {A : Mat K n r} (ha : Table g A a) (m s : ℕ) :
    Table g (Matrix.of (MM.resize m s A)) a := by
  obtain ⟨d,hd,hs,he⟩ := ha
  refine ⟨d,hd,hs,?_⟩
  intro i j
  simp only [Matrix.of_apply,MM.resize]
  cases MM.inside n i.val <;> cases MM.inside r j.val <;>
    simp only [Option.map_none,Option.map_some,Option.getD_some,Option.getD_none,mul_zero]
  all_goals first | exact g.zero _ | exact he _ _

end WLMI.Height
end
