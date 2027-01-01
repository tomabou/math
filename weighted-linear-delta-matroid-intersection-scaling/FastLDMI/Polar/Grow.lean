import FastLDMI.Polar.Transport

/-!
# Cost along a positive edge

At a hub the price goes up. All other prices go down. An even
exposure keeps the maximum budget only if precisely one of the
flat coordinates is selected.
-/
open Matrix Finset
open scoped Matrix symmDiff
namespace FastLDMI.Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Y : Rep V K} {q : V → ℤ} {w l : ℤ} {h i : V} {J : Finset V}

def grow (q : V → ℤ) (h : V) (l : ℤ) (i : V) :=
  if i = h then q i + l else q i - l

def flat (h : V) : Finset V := ({h} : Finset V)ᶜ

def shift (V : Type) [Fintype V] (l : ℤ) := ((Fintype.card V : ℤ) - 2) * l

def Even (P : Rep V K) := ∀ J, Shows P J → J.card % 2 = 0

def Single (h : V) (J : Finset V) (i : V) := J ∆ {h} = {i}

theorem flat_scale (q : V → ℤ) (h : V) (l : ℤ) (i : V) :
    scale (grow q h l) (flat h) i = scale q (flat h) i - l := by
  by_cases e : i = h <;> simp [flat,grow,scale,price,spot,e] <;> omega

omit [Fintype V] in
theorem scale_grow (q : V → ℤ) (h : V) (l : ℤ) (J : Finset V) (i : V) :
    scale (grow q h l) J i =
      scale q J i + l - 2 * (if i ∈ J ∆ {h} then l else 0) := by
  by_cases e : i = h <;> by_cases t : i ∈ J
  · subst i; simp [grow,scale,price,spot,t,mem_symmDiff]
  · subst i; simp [grow,scale,price,spot,t,mem_symmDiff]; omega
  · simp [grow,scale,price,spot,t,e,mem_symmDiff]; omega
  · simp [grow,scale,price,spot,t,e,mem_symmDiff]; omega

theorem score_grow (q : V → ℤ) (h : V) (l : ℤ) (J : Finset V) :
    score (grow q h l) J =
      score q J + shift V l - 2 * (((J ∆ {h}).card : ℤ) - 1) * l := by
  simp only [score,scale_grow,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,card_univ,nsmul_eq_mul,shift]
  ring

omit [Fintype V] in
theorem nonempty_flat (even : J.card % 2 = 0) (h : V) : 1 ≤ (J ∆ {h}).card := by
  by_contra g
  have t := card_eq_zero.mp (by omega : (J ∆ {h}).card = 0)
  have z : J = {h} := by
    ext i; have b : i ∉ J ∆ {h} := by rw [t]; simp
    simp only [mem_symmDiff] at b; tauto
  simp [z] at even

omit [Fintype V] in
theorem Single.eq (e : Single h J i) : J = {i} ∆ {h} := by
  unfold Single at e; rw [← e]
  ext k; simp only [mem_symmDiff]; tauto

theorem Under.grow (u : Under P q w) (e : Even P) (l : ℤ) (a : 0 ≤ l) (h : V) :
    Under P (Polar.grow q h l) (w + shift V l) := by
  intro J g
  rw [score_grow]
  have n : 1 ≤ ((J ∆ {h}).card : ℤ) := by exact_mod_cast nonempty_flat (e J g) h
  have t : 0 ≤ 2 * (((J ∆ {h}).card : ℤ) - 1) * l := by
    exact mul_nonneg (mul_nonneg (by omega) (by omega)) a
  have := u J g
  omega

theorem achieves_grow (u : Under P q w) (e : Even P) (a : 0 < l) (g : Shows P J) :
    score (grow q h l) J = w + shift V l ↔ score q J = w ∧ ∃ i, Single h J i := by
  rw [score_grow]
  have n := nonempty_flat (e J g) h
  by_cases d : (J ∆ {h}).card = 1
  · obtain ⟨i,y⟩ := card_eq_one.mp d
    have x : ∃ i, Single h J i := ⟨i,y⟩
    rw [and_iff_left x,d]; simp
  have t : 0 < 2 * (((J ∆ {h}).card : ℤ) - 1) * l := by
    exact mul_pos (mul_pos (by omega) (by omega)) a
  have k := u J g
  refine iff_of_false (by omega) (fun z => ?_)
  obtain ⟨_,i,x⟩ := z
  exact d (card_eq_one.mpr ⟨i,x⟩)

end FastLDMI.Polar
