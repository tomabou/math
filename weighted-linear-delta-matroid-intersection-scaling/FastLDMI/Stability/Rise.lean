import FastLDMI.Stability.Order

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {R N : Change V K} {h : V} {u v : H V → K}

variable {q : V → ℤ} {t l : ℤ}

theorem dichotomy (h : V) (i : H V) :
    (∃ j, i = spot (flat h) j) ∨ (∃ j, i = other (flat h) j) := by
  cases i with
  | inl i =>
    by_cases d : i ∈ flat h
    · exact Or.inl ⟨i,by simp [spot,d]⟩
    exact Or.inr ⟨i,by simp [spot,other,d]⟩
  | inr i =>
    by_cases d : i ∈ flat h
    · exact Or.inr ⟨i,by simp [spot,other,d]⟩
    exact Or.inl ⟨i,by simp [spot,d]⟩

theorem down (q : V → ℤ) (h : V) (l : ℤ) (i : V) :
    price (grow q h l) (spot (flat h) i) = price q (spot (flat h) i) - l :=
  flat_scale .. 

theorem up (q : V → ℤ) (h : V) (l : ℤ) (i : V) :
    price (grow q h l) (other (flat h) i) = price q (other (flat h) i) + l := by
  have e (s : V → ℤ) : price s (other (flat h) i) = - scale s (flat h) i :=
    congrFun (price_other s (flat h)) i
  rw [e,e,flat_scale]
  omega

theorem delta (q : V → ℤ) (h : V) {l : ℤ} (p : 0 < l) (i : H V) :
    price q i - l ≤ price (grow q h l) i ∧ price (grow q h l) i ≤ price q i + l := by
  rcases dichotomy h i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [down]; omega
  · rw [up]; omega

theorem Fits.grow (w : Fits q t N) (h : V) (p : 0 < l) :
    Fits (Polar.grow q h l) (t+2*l) N := by
  intro i j n
  have a := delta q h p i
  have b := delta q h p j
  have s : price q i ≤ price q j + t := w n
  change _ ≤ price (Polar.grow q h l) j + (t+2*l)
  omega

theorem high_X (w : Fits q t N) (h : V) (p : 0 < l) (u : H V → K) :
    X h (front (grow q h l) (t+2*l) N *ᵥ u) = 0 := by
  ext i
  apply sum_eq_zero
  intro j _
  suffices f : front (grow q h l) (t+2*l) N (spot (flat h) i) j = 0 by exact mul_eq_zero.mpr (.inl f)
  rw [front,lead_apply,down]
  split
  · by_contra n
    have a : price q (spot (flat h) i) ≤ price q j + t := w n
    have b := delta q h p j
    omega
  · rfl

theorem high_Y (w : Fits q t N) (h : V) (p : 0 < l) (u : H V → K) :
    Y h (front (grow q h l) (t+2*l) N *ᵥ u) =
      Y h (front q t N *ᵥ put (flat h) (X h u) 0) := by
  ext i
  apply sum_congr rfl
  intro j _
  change front _ _ N (other (flat h) i) j * u j =
    front _ _ N (other (flat h) i) j * put (flat h) (X h u) 0 j
  rw [front,lead_apply,up,front,lead_apply]
  rcases dichotomy h j with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [down,show put (flat h) (X h u) 0 (spot (flat h) k) = u (spot (flat h) k) from
      congrFun (top_put ..) k]
    split_ifs <;> first | rfl | omega
  rw [up,show put (flat h) (X h u) 0 (other (flat h) k) = 0 from
    congrFun (bot_put ..) k,mul_zero]
  split
  · by_cases n : N (other (flat h) i) (other (flat h) k) = 0
    · rw [n,zero_mul]
    have a : price q (other (flat h) i) ≤ price q (other (flat h) k) + t := w n
    omega
  · rw [zero_mul]

end
end FastLDMI.Stability
