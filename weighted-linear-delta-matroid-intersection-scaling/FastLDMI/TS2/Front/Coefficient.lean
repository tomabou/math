import FastLDMI.TS2.Front.Choice

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Buckets
noncomputable section
namespace Front

open MM Schur
open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n l j k m : ℕ} {L M : List V} {w : V → ℕ} {x y : V}
    {A : Matrix V (Fin n) K} {s : Seed}

variable {P Q : Picks V K n} {r : Report K m n} {e : Fin m → V}

def coeff (P : Picks V K n) (A : Matrix V (Fin n) K) : Matrix V V K :=
  Matrix.of fun x y => ∑ i : Fin P.length, if code P i = y then A x ⬝ᵥ back P i else 0

namespace Choice
variable {D : Finset V} (t : Choice w A D P)
include t

theorem eval (x : V) (i : Fin P.length) : coeff P A x (code P i) = A x ⬝ᵥ back P i := by
  simp [coeff,t.inj.eq_iff]

theorem cost (i : Fin P.length) (m : x ∈ D) (h : A x ⬝ᵥ back P i ≠ 0) :
    w x ≤ w (code P i) := by
  obtain ⟨j,p,l⟩ := t.hit _ m h
  rw [t.unit] at p
  by_cases a : j = i
  · exact (a ▸ l)
  exact (p (if_neg a)).elim

theorem bound_cost (m : x ∈ D) (l : y ∈ keys P) (h : coeff P A x y ≠ 0) : w x ≤ w y := by
  rw [←code_range] at l
  obtain ⟨i,_,rfl⟩ := mem_image.mp l
  rw [t.eval] at h
  exact t.cost i m h

theorem erase (q : Fin n → K) (i : Fin P.length) :
    A (code P i) ⬝ᵥ (q - ∑ j, (A (code P j) ⬝ᵥ q) • back P j) = 0 := by
  simp [dotProduct_sub,dotProduct_sum,dotProduct_smul,t.unit]

theorem value (m : x ∈ D) (q : Fin n → K) :
    A x ⬝ᵥ q = ∑ y ∈ keys P, coeff P A x y * (A y ⬝ᵥ q) := by
  have z : A x ⬝ᵥ (q - ∑ j, (A (code P j) ⬝ᵥ q) • back P j) = 0 := by
    by_contra n
    obtain ⟨i,r,_⟩ := t.hit _ m n
    exact r (t.erase q i)
  rw [←code_range,sum_image t.inj.injOn]
  rw [dotProduct_sub,dotProduct_sum,sub_eq_zero] at z
  refine z.trans (sum_congr rfl fun i _ => ?_)
  rw [t.eval,dotProduct_smul,smul_eq_mul,mul_comm]

theorem row (m : x ∈ D) (i : Fin n) :
    A x i = ∑ y ∈ keys P, coeff P A x y * A y i := by
  simpa using t.value m (Star.unitVec K i)

theorem size : (keys P).card = P.length := by
  rw [←code_range,card_image_of_injective _ t.inj,card_univ,Fintype.card_fin]

theorem free (u : Fin P.length → K) :
    ∃ q : Fin n → K, ∀ i, A (code P i) ⬝ᵥ q = u i := by
  refine ⟨∑ j, u j • back P j,?_⟩
  intro i
  simp [dotProduct_sum,dotProduct_smul,t.unit]

end Choice

end Front

end
end FastLDMI.TS2
