import FastLDMI.Ground.Small

/-! # Scalar formulas for inversion of all bottom blocks -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Ground
open Polar Arbor
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m p : V → V} {L : Matrix V V K} {i j : V}

def minor (L : Matrix V V K) (i j : V) :=
  L i i * L j j - L i j * L j i

def inverse (p : V → V) (L : Matrix V V K) : Matrix V V K :=
  Matrix.of fun i j =>
    if p i = i then (if i = j then (L i i)⁻¹ else 0) else
    (if i = j then L (p i) (p i) else -L i j) * (minor L i (p i))⁻¹

omit [Fintype V] [DecidableEq V] in
theorem reverse (L : Matrix V V K) (i j : V) : minor L j i = minor L i j := by
  unfold minor; ring

namespace Small
variable (w : Small p m) (l : LocalTo m L)
include w l

theorem nonzero (u : IsUnit L.det) (v : p i ≠ i) : minor L i (p i) ≠ 0 := by
  have h := (l.border (m i)).unit (w.span v) u
  rw [Matrix.det_fin_two] at h
  simpa [minor] using h.ne_zero

omit w [Fintype V] in
theorem inv_local : LocalTo m (inverse p L) := by
  intro a b n
  by_contra t
  have d : a ≠ b := fun e => t (congrArg _ e)
  exact n (by simp [inverse,d,l.zero t])

theorem inv_eq (u : IsUnit L.det) : inverse p L = L⁻¹ := by
  symm; apply Matrix.inv_eq_right_inv
  ext a b
  rw [Matrix.one_apply]
  by_cases c : m a = m b
  · rw [w.row l]
    by_cases v : p a = a
    · have d : a = b := by simpa [v,eq_comm] using (w.part a b).mp c.symm
      subst b
      have r : L a a ≠ 0 := by
        have f := w.row l L⁻¹ a a
        rw [mul_nonsing_inv _ u,one_apply_eq,if_pos v,add_zero] at f
        exact (mul_ne_zero_iff.mp (f ▸ one_ne_zero : L a a * L⁻¹ a a ≠ 0)).1
      simp [inverse,v,r]
    have d := w.nonzero l u v
    have e : p (p a) ≠ p a := by rw [w.back]; exact Ne.symm v
    have h : minor L (p a) (p (p a)) = minor L a (p a) := by rw [w.back,reverse]
    rcases (w.part a b).mp c.symm with rfl|rfl
    · simp only [inverse,of_apply,if_neg v,if_neg e,h]
      rw [← mul_assoc,← mul_assoc,← add_mul,mul_neg,← sub_eq_add_neg]
      exact mul_inv_cancel₀ d
    simp [inverse,w.back,v,Ne.symm v,minor]
    ring
  rw [if_neg (show a ≠ b from fun e => c (congrArg m e))]
  exact (l.mul (inv_local l)).zero c

end Small
end
end FastLDMI.Ground
