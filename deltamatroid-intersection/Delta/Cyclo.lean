module

public import Delta.Fourier
public import Mathlib.RingTheory.AdjoinRoot

/-! The transform ring. Representatives of length ρm need not be canonical.
For a residue known to have length at most m, subtraction of two coefficients
recovers each entry. -/
@[expose] public section

namespace Delta
namespace Fourier
open Polynomial Finset
noncomputable section

def Radix (ρ : ℕ) := ρ = 2 ∨ ρ = 3
variable {ρ m t : ℕ}

theorem Radix.pos (h : Radix ρ) : 0 < ρ := by rcases h with h|h <;> omega
theorem Radix.bounds (h : Radix ρ) : 2 ≤ ρ ∧ ρ ≤ 3 := by rcases h with h|h <;> omega

variable (F : Type*) [Field F]

def modulus (ρ m : ℕ) : F[X] := if ρ = 2 then X^m+1 else X^(m+m)+X^m+1

abbrev RingAt (ρ m : ℕ) := AdjoinRoot (modulus F ρ m)
abbrev project (ρ m : ℕ) : F[X] →+* RingAt F ρ m := AdjoinRoot.mk _
abbrev y (ρ m : ℕ) : RingAt F ρ m := project F ρ m X

theorem relation₂ (m : ℕ) : y F 2 m ^ m + 1 = 0 := by
  have h := AdjoinRoot.mk_self (f := modulus F 2 m)
  change project F 2 m (X^m + 1) = 0 at h
  rw [map_add,map_pow,map_one] at h
  exact h

theorem relation₃ (m : ℕ) : (y F 3 m ^ m)^2 + y F 3 m ^ m + 1 = 0 := by
  have h := AdjoinRoot.mk_self (f := modulus F 3 m)
  change project F 3 m (X^(m+m) + X^m + 1) = 0 at h
  rw [map_add,map_add,map_pow,map_pow,map_one,pow_add,← pow_two] at h
  exact h

theorem root_power (h : Radix ρ) (m : ℕ) : y F ρ m ^ (m*ρ) = 1 := by
  rw [pow_mul]
  rcases h with rfl|rfl
  · linear_combination (y F 2 m ^ m - 1) * relation₂ F m
  · linear_combination (y F 3 m ^ m - 1) * relation₃ F m

theorem root_cancel (h : Radix ρ) (m k : ℕ) (hk : ¬ρ ∣ k) :
    (∑ i : Fin ρ, y F ρ m ^ ((m*k)*i.val)) = 0 := by
  have hh : (y F ρ m ^ m)^ρ = 1 := by rw [← pow_mul,root_power F h]
  have hm := mt Nat.dvd_of_mod_eq_zero hk
  simp only [pow_mul,← period hh k]
  rcases h with rfl|rfl
  · rw [show k%2 = 1 by omega]
    simpa [Fin.sum_univ_two,add_comm] using relation₂ F m
  · rw [Fin.sum_univ_three]
    have he : k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases he with he|he
    · rw [he]
      simpa [add_assoc,add_comm,add_left_comm] using relation₃ F m
    · have h4 : ((y F 3 m ^ m)^2)^2 = y F 3 m ^ m := by
        rw [← pow_mul,show 2*2 = 3+1 by rfl,pow_succ,hh,one_mul]
      rw [he]
      simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,show (2 : Fin 3).val = 2 by rfl,h4]
      simpa [add_assoc,add_comm,add_left_comm] using relation₃ F m

theorem root (h : Radix ρ) (he : ρ^t = m*ρ) : Root ρ t (y F ρ m) := by
  refine ⟨h.pos,by rw [he,root_power F h],?_⟩
  intro a ha k hk
  rw [Nat.eq_of_mul_eq_mul_right h.pos (ha.symm.trans he)]
  exact root_cancel F h m k hk

theorem modulus_deg (h : Radix ρ) (hm : 0 < m) :
    (modulus F ρ m).natDegree = m*(ρ-1) := by
  rcases h with rfl|rfl
  · simp [modulus]
  · have hh : (X^m : F[X]).natDegree < (X^(m+m) : F[X]).natDegree := by
      rw [natDegree_X_pow,natDegree_X_pow]; omega
    simp [modulus,natDegree_add_eq_left_of_natDegree_lt hh,mul_two]

variable {F}

theorem repeat_coeff (h : Radix ρ) (hm : 0 < m)
    {a : F[X]} (ha : a.natDegree < m*ρ) (hz : project F ρ m a = 0)
    (k : ℕ) (hk : k < m) : a.coeff k = a.coeff (k + m*(ρ-1)) := by
  obtain ⟨b,rfl⟩ := AdjoinRoot.mk_eq_zero.mp hz
  by_cases hb : b = 0
  · simp [hb]
  have ht := modulus_deg F h hm
  have h₀ : m*(ρ-1)+m = m*ρ := by
    rw [← Nat.mul_succ, show (ρ-1).succ = ρ by have := h.pos; omega]
  have hn : 0 < (modulus F ρ m).natDegree := by
    rw [ht]; exact Nat.mul_pos hm (by have := h.bounds; omega)
  rw [natDegree_mul (ne_zero_of_natDegree_gt hn) hb,ht] at ha
  have hs : b.natDegree < m := by omega
  rcases h with rfl|rfl
  · simp only [modulus,↓reduceIte,add_mul,one_mul,coeff_add,
      show m*(2-1) = m by simp, Nat.le_add_left, Nat.add_sub_cancel, coeff_eq_zero_of_natDegree_lt
        (by omega : b.natDegree < k+m),coeff_X_pow_mul',not_le.mpr hk,zero_add,add_zero]
  · have h₁ : k+(m+m) = k+m+m := by omega
    have ht' : m*(3-1) = m+m := by omega
    simp only [modulus,show (3:ℕ) ≠ 2 by decide,↓reduceIte,add_mul,one_mul,coeff_add,ht']
    rw [coeff_X_pow_mul, h₁, coeff_X_pow_mul]
    simp [coeff_X_pow_mul',not_le.mpr hk,not_le.mpr (by omega : k < m+m),
      coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < k+m),
      coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < k+m+m)]

theorem recover_coeff (h : Radix ρ) (hm : 0 < m) {a b : F[X]}
    (ha : a.natDegree < m*ρ) (hb : b.natDegree < m)
    (he : project F ρ m a = project F ρ m b)
    (k : ℕ) (hk : k < m) : a.coeff k - a.coeff (k+m*(ρ-1)) = b.coeff k := by
  have h₁ := Nat.le_mul_of_pos_right m h.pos
  have h₂ := Nat.le_mul_of_pos_right m (by have := h.bounds; omega : 0 < ρ-1)
  have hh := repeat_coeff h hm ((natDegree_sub_le a b).trans_lt (by omega))
    (by rw [map_sub,he,sub_self]) k hk
  rw [coeff_sub,coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < k+m*(ρ-1)),
    sub_zero] at hh
  exact sub_eq_iff_eq_add'.mpr (by rw [← hh,sub_add_cancel])

end
end Fourier
end Delta
