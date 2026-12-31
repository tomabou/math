import Rank2.Forest.Remote

/-! A failed pair probe for the third table produces (15), using
one of its two outside support points and at most two further moves. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {K : Type} [Field K] {B : Support m} {T : Tree B}
    {C : Mid m K} {π : Left m K} {b : Right m K} {i j : Fin m} {t : Fin m → K}

def Trigger (T : Tree B) (b : Right m K) (C : Mid m K) (i j : Fin m) (t : Fin m → K) :=
  (B i = false ∧ Exposes T b C i j t) ∨ (B j = false ∧ Exposes T b C j i t)

theorem pairMask_swap (i j : Fin m) : pairMask i j = pairMask j i := by
  ext k
  simp [pairMask,or_comm]

theorem trigger (ho : T.Oriented C b) (hl : Live B b)
    (hi : col b i ≠ 0) (hj : col b j ≠ 0)
    (hp : π * mask B K = π) (hz : π*b = 0)
    (hd : ∀ r, B r = true → orient C b r r = 0)
    (h : ¬Vanishes (outsideRow π C B) C b (pairMask i j) t) :
    Trigger T b C i j t := by
  cases hei : B i <;> cases hej : B j
  · by_cases h₁ : Found T b C i t
    · exact Or.inl ⟨hei,Or.inl h₁⟩
    · exact Or.inr ⟨hej,by_contradiction fun h₂ =>
        h (remote_quiet ho hl hi hj hei hej hp hz h₁ h₂)⟩
  · rw [pairMask_swap] at h
    exact Or.inl ⟨hei,crossing_progress ho hl hi hej hei hp hz (hd _ hej) h⟩
  · exact Or.inr ⟨hej,crossing_progress ho hl hj hei hej hp hz (hd _ hei) h⟩
  · exact (h (both_inside C π b t hei hej)).elim

theorem OnLine.coherent {J : Type} [Fintype J] {R : Matrix (Line m) J K}
    (h : OnLine B b (actual R)) (u : Matrix J Unit K) :
    Coherent B b (R*u) := by
  choose z hz using h
  refine ⟨∑ i, u i () * z i,fun i hi => ?_⟩
  rw [col_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun c _ => by rw [hz c i hi,smul_smul]

theorem coherent_nonzero {b' : Right m K} (h : Coherent B b b')
    (hne : col b' T.root ≠ 0) :
    ∃ k : K, k ≠ 0 ∧ ∀ i, B i = true → col b' i = k • col b i := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun e => hne (by rw [hk _ T.mem,e,zero_smul]),hk⟩

theorem oriented_congr {b' : Right m K} (h : Coherent B b b')
    (hl : Live B b) (ho : T.Oriented C b) (hne : col b' T.root ≠ 0) :
    T.Oriented C b' ∧ Live B b' := by
  obtain ⟨k,hk,hk'⟩ := coherent_nonzero (T := T) h hne
  have hh (i j) (hi : B i = true) (hj : B j = true)
      (he : orient C b i j ≠ 0) : orient C b' i j ≠ 0 := by
    rw [orient,hk' i hi,hk' j hj,Matrix.mul_smul,smul_wedge,wedge_smul]
    exact mul_ne_zero hk (mul_ne_zero hk he)
  refine ⟨fun i hi hn => ⟨hh _ _ (T.stays i hi) hi (ho i hi hn).1,
    hh _ _ hi (T.stays i hi) (ho i hi hn).2⟩,?_⟩
  intro i hi
  rw [hk' i hi]
  exact smul_ne_zero hk (hl i hi)

end Rank2.Forest
