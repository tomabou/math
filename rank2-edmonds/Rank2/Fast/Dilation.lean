import Rank2.Fast.Convolution

/-! Cost accounting for balanced recursions and tables of multipliers. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}

def Family (d : ℕ) (s D : ℝ) (P : ℕ[X]) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (q : Conv d n) (w : ℕ),
    Multiplies q w P ∧ (w:ℝ) ≤ D*(n:ℝ)^s

theorem family (hε : 0 < ε) :
    ∃ (a : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d, a ≤ d → Family d (1+ε) D P := by
  obtain ⟨a,D,P,hD,hp⟩ := multiply hε
  exact ⟨a,D,P,hD,fun d hd n hn => hp d n hd hn⟩

def Dyad (n : ℕ) := ∃ t : ℕ, n = 2^t

theorem Dyad.pos (h : Dyad n) : 0 < n := by
  obtain ⟨t,rfl⟩ := h
  positivity

theorem Dyad.twice (h : Dyad n) : Dyad (2*n) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t+1,(pow_succ' ..).symm⟩

theorem pad (n : ℕ) (hn : 0 < n) : ∃ m, Dyad m ∧ n ≤ m ∧ m ≤ 2*n := by
  refine ⟨2^(Nat.log 2 n+1),⟨_,rfl⟩,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le,?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')

theorem dyadic {X : ℕ → Prop} (h₀ : X 1) (hs : ∀ n, Dyad n → X n → X (2*n))
    (hn : Dyad n) : X n := by
  obtain ⟨t,rfl⟩ := hn
  induction t with
  | zero => simpa using h₀
  | succ t ih => rw [pow_succ']; exact hs _ ⟨t,rfl⟩ ih

variable {s D U V : ℝ}

theorem growing (hs : 1 ≤ s) (hn : 0 < n) : (n:ℝ) ≤ (n:ℝ)^s := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  simpa using Real.rpow_le_rpow_of_exponent_le hn' hs

theorem dilation (hs : 1 < s) (hU : 0 < U) (hV : 0 < V) :
    ∃ D : ℝ, 0 < D ∧ U ≤ D ∧
      ∀ n : ℕ, 2*(D*(n:ℝ)^s)+V*(n:ℝ)^s ≤ D*((2*n:ℕ):ℝ)^s := by
  let y := (2:ℝ)^s
  have hy : 2 < y := by
    simpa [y] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hs
  let D := U+V/(y-2)
  have hv : 0 < V/(y-2) := div_pos hV (by linarith)
  refine ⟨D,by unfold D; positivity,by unfold D; linarith,fun n => ?_⟩
  have he : V ≤ D*(y-2) :=
    (div_le_iff₀ (by linarith : 0 < y-2)).mp (by unfold D; linarith)
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc D]
  calc
    _ = (2*D+V)*(n:ℝ)^s := by ring
    _ ≤ D*y*(n:ℝ)^s := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem mul_scale (hw : (w:ℝ) ≤ D*((c*n:ℕ):ℝ)^s) :
    (w:ℝ) ≤ D*(c:ℝ)^s*(n:ℝ)^s := by
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),← mul_assoc] at hw
  exact hw

end Rank2.Fast

