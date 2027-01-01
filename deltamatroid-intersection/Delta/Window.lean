module

public import Delta.Shift

/-! Extensional semantics of coefficient windows. Division notation here
describes a slice. The code for a slice consists of individual reads. -/
@[expose] public section

namespace Delta
open Polynomial Matrix Finset
noncomputable section
variable {F I J K : Type*} [Field F] {d k h : ℕ}

def take (n : ℕ) (p : F[X]) := p %ₘ X^n
def skip (n : ℕ) (p : F[X]) := p /ₘ X^n

theorem splice (n : ℕ) (p : F[X]) : take n p + X^n * skip n p = p :=
  modByMonic_add_div _ _

theorem take_high (p : F[X]) (hk : d ≤ k) : (take d p).coeff k = 0 := by
  have h := degree_modByMonic_lt p (monic_X_pow d)
  rw [degree_X_pow, degree_lt_iff_coeff_zero] at h
  exact h k hk

theorem take_low (p : F[X]) (hk : k < d) : (take d p).coeff k = p.coeff k := by
  have e := congrArg (fun q : F[X] => q.coeff k) (splice d p)
  simpa [coeff_X_pow_mul', not_le.mpr hk] using e

theorem skip_coeff (n k : ℕ) (p : F[X]) : (skip n p).coeff k = p.coeff (k+n) := by
  have e := congrArg (fun q : F[X] => q.coeff (k+n)) (splice n p)
  simpa only [coeff_add, take_high p (Nat.le_add_left n k), zero_add, coeff_X_pow_mul] using e

theorem skip_spec {p : F[X]} (h : X^d ∣ p) : X^d * skip d p = p := by
  have he : take d p = 0 := (modByMonic_eq_zero_iff_dvd (monic_X_pow d)).mpr h
  simpa only [he,zero_add] using splice d p

theorem take_degree (n : ℕ) (p : F[X]) : (take n p).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr (fun _ h => take_high _ h.le)

theorem skip_degree (n : ℕ) (p : F[X]) : (skip n p).natDegree = p.natDegree - n := by
  rw [skip, natDegree_divByMonic _ (monic_X_pow n), natDegree_X_pow]

def Vanish (G : Matrix I J F[X]) (h : ℕ) := ∀ i j, X ^ h ∣ G i j

theorem Vanish.factor {G : Matrix I J F[X]} (g : Vanish G h) :
    (X : F[X]) ^ h • G.map (skip h) = G := by
  ext i j : 1
  exact skip_spec (g i j)

theorem Vanish.concat [Fintype J] {G : Matrix I J F[X]} {P : Matrix J K F[X]}
    (g : Vanish G d) (p : Vanish (G.map (skip d) * P) k) : Vanish (G*P) (d+k) := by
  intro i j
  rw [← g.factor, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, pow_add]
  exact mul_dvd_mul_left _ (p i j)

theorem window [Fintype J] (G : Matrix I J F[X]) (P : Matrix J K F[X])
    (i : I) (j : K) (hk : k < h) :
    ((G.map (take h) * P) i j).coeff k = ((G*P) i j).coeff k := by
  have hd : X^h ∣ ((G*P) i j - (G.map (take h) * P) i j) := by
    rw [← Matrix.sub_apply, ← Matrix.sub_mul, Matrix.mul_apply]
    apply Finset.dvd_sum
    intro l _
    apply dvd_mul_of_dvd_left
    rw [Matrix.sub_apply, map_apply]
    exact ⟨_,sub_eq_iff_eq_add'.mpr (splice h (G i l)).symm⟩
  have he := X_pow_dvd_iff.mp hd k hk
  rw [coeff_sub, sub_eq_zero] at he
  exact he.symm

end
end Delta
