module

public import Delta.Coefficients
public import Delta.Minor

/-! One order of approximation by a constant column elimination. -/
@[expose] public section

namespace Delta
open Matrix Polynomial Finset View
noncomputable section
variable {W F I J : Type*} [Field F] [DecidableEq J]

def grow (s : J → ℕ) (P : Finset J) (j : J) := s j + if j ∈ P then 1 else 0

def stage (P : Finset J) (T : Matrix J J F) : Matrix J J F[X] :=
  of fun i j => if j ∈ P then (if i = j then X else 0)
    else C ((1 : Matrix J J F) i j - T i j)

theorem stage_small (P : Finset J) (T : Matrix J J F) : Small (stage P T) 1 := by
  intro i j
  simp only [stage, of_apply]
  split
  · split <;> simp
  · simp

variable [Fintype I] [Fintype J]

theorem mass_grow (s : J → ℕ) (P : Finset J) : mass (grow s P) = mass s + P.card := by
  unfold mass grow
  rw [sum_add_distrib, sum_boole]
  simp

structure Approx (G : Matrix I J F[X]) (s : J → ℕ) (h : ℕ)
    (P : Matrix J J F[X]) (δ : J → ℕ) : Prop where
  reg : P.det ≠ 0
  low : Vanish (G * P) h
  small : Small P h
  bound : Bound P s δ
  budget : mass δ ≤ mass s + Fintype.card I * h

variable {G : Matrix I J F[X]} {L : Matrix J I F} {P : Finset J} {s : J → ℕ}

theorem Profile.stage_det {D : Matrix I J F} (h : Profile D s P L) :
    (stage P (L*D)).det ≠ 0 := by
  let S := stage P (L*D)
  have hs (i : J) (hi : i ∉ P) (j : J) :
      S i j = 1 * (1 : Matrix J J F[X]) i j := by
    have hl : (L*D) i j = 0 := by simp [Matrix.mul_apply, h.spare i hi]
    by_cases he : i = j
    · subst j; simp [S,stage,hi,hl]
    · simp [S, stage, he, hl, Matrix.one_apply]
  have hc : S.submatrix (fun i : P => i.val) (fun i : P => i.val) =
      (X : F[X]) • (1 : Matrix P P F[X]) := by
    ext i j : 1
    simp only [submatrix_apply, S, stage, of_apply, j.property, ↓reduceIte,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Subtype.ext_iff]
    split <;> simp
  change S.det ≠ 0
  rw [det_mask S P 1 hs, hc, det_smul, det_one, one_pow, mul_one, mul_one]
  exact pow_ne_zero _ X_ne_zero

theorem Profile.stage_bound {D : Matrix I J F} (h : Profile D s P L) :
    Bound (stage P (L*D)) s (grow s P) := by
  intro i j
  by_cases hj : j ∈ P
  · by_cases he : i = j
    · subst i; intro _; simp [stage, grow, hj]
    · simp only [stage, of_apply, hj, he, ↓reduceIte]; exact Fits.zero
  · simp only [stage, of_apply, hj, ↓reduceIte]
    intro hn
    have hs : s i ≤ s j := by
      by_contra! ht
      have hi : i ≠ j := fun he => (he ▸ ht : s j < s j).false
      simp [h.order i j ht, hi] at hn
    simpa [grow,hj] using hs

theorem Profile.approx (h : Profile (G.map constantCoeff) s P L) :
    Approx G s 1 (stage P (L*G.map constantCoeff)) (grow s P) := by
  let D := G.map constantCoeff
  let S := stage P (L*D)
  have he : S.map constantCoeff = 1 - L*D := by
    ext i j
    by_cases hj : j ∈ P
    · have hp : (L*D) i j = (1 : Matrix J J F) i j := h.unit _ hj _
      rw [Matrix.sub_apply, hp, sub_self]
      by_cases hi : i = j <;> simp [S, stage, hj, hi, constantCoeff_apply, coeff_X]
    · simp [S, stage, hj, constantCoeff_apply, coeff_C]
  have hz : (G*S).map constantCoeff = 0 := by
    rw [Matrix.map_mul, he, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.project, sub_self]
  refine ⟨h.stage_det, ?_, stage_small _ _, h.stage_bound, ?_⟩
  · intro i j
    rw [pow_one, X_dvd_iff]
    exact congrArg (fun M : Matrix I J F => M i j) hz
  · rw [mass_grow, Nat.mul_one]
    exact Nat.add_le_add_left h.card_le _

variable {Γ : View W F} {r : Rate}

theorem buildStage {A : W → Matrix J J F} (ha : Γ.Mat A) (P : Finset J) :
    BuildP r Γ (Fintype.card J * Fintype.card J * (1+1) * 1) fun w => stage P (A w) := by
  refine buildSmall (d := 1) (fun _ _ => stage_small _ _) ?_
  intro i j k _
  by_cases hj : j ∈ P
  · by_cases he : i = j
    · subst i
      by_cases hk : k = 1
      · simp only [stage, of_apply, hj, ↓reduceIte, coeff_X, hk]; exact Γ.one.build
      · simp only [stage, of_apply, hj, ↓reduceIte, coeff_X, hk]; exact Γ.zero.build
    · simp only [stage, of_apply, hj, he, ↓reduceIte, coeff_zero]; exact Γ.zero.build
  · have h1 : Γ.Has fun _ => (1 : Matrix J J F) i j := by
      rw [Matrix.one_apply]
      split
      · exact Γ.one
      · exact Γ.zero
    by_cases hk : k = 0
    · simp only [stage, of_apply, hj, ↓reduceIte, coeff_C, hk]
      exact h1.minus (ha i j)
    · simp only [stage, of_apply, hj, ↓reduceIte, coeff_C, hk]; exact Γ.zero.build

def Made (A : W → Matrix I J F[X]) (s : J → ℕ) (h : ℕ) (Γ : View W F) : Prop :=
  ∃ P δ, Γ.HasP P ∧ ∀ w, Γ.live w → Approx (A w) s h (P w) δ

theorem order_one {A : W → Matrix I J F[X]} (ha : Γ.First A 1) (s : J → ℕ)
    (hj : 0 < Fintype.card J) (hi : Fintype.card I ≤ Fintype.card J) (hl : Fintype.card J ≤ r.limit) :
    Plan r Γ (profCost r (Fintype.card J) (Fintype.card J) +
      (r.price*Fintype.card J*Fintype.card J + Fintype.card J * Fintype.card J * (1+1)*1))
      (Made A s 1) := by
  let D := fun w => (A w).map constantCoeff
  have hd : Γ.Mat D := fun i j => ha i j 0 (by decide)
  refine (profile D s hd hl le_rfl hi).bind ?_
  rintro Δ e ⟨P,L,hL,h⟩
  refine (squareMul hL (hd.mono e) hj hl le_rfl hi le_rfl).bind ?_
  intro Λ b ht
  exact (buildStage ht P).post fun _ c hs =>
    ⟨_,_,hs,fun w hw => (h w ((b.trans c).1 _ hw)).approx⟩

end
end Delta
