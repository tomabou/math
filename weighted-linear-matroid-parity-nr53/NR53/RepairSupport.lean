import NR53.ContactMask
import NR53.RankTwo

/-! R.1. A lower bound for the prices of the support also applies to the zero vector. No choice of a minimum or division is needed for a one-sided transformation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair
open Matrix Finset Skew
variable {F I J U : Type} [Field F] [Fintype I] [DecidableEq I]
  {P Q R : I → ℤ} {D G K M : Matrix I I F} {x y : I → F} {i j : I} {a b : ℤ}

def Above (P : I → ℤ) (x : I → F) (a : ℤ) :=
  ∀ i, x i ≠ 0 → a ≤ P i

def Carries (P Q : I → ℤ) (D : Matrix I I F) :=
  ∀ i j, D i j ≠ 0 → P j ≤ Q i

def Safe (P : I → ℤ) (K : Matrix I I F) :=
  ∀ i j, K i j ≠ 0 → 0 ≤ P i + P j

def transport (D K : Matrix I I F) := D * K * Dᵀ

theorem mul_trace (t : (D*K) i j ≠ 0) : ∃ k, D i k ≠ 0 ∧ K k j ≠ 0 := by
  by_contra! h
  exact t (by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro k _
    by_cases z : D i k = 0
    · simp [z]
    · simp [h k z])

theorem vec_trace (t : (D *ᵥ x) i ≠ 0) : ∃ k, D i k ≠ 0 ∧ x k ≠ 0 := by
  by_contra! h
  apply t
  rw [Matrix.mulVec,dotProduct]
  apply sum_eq_zero
  intro k _
  by_cases z : D i k = 0
  · simp [z]
  · simp [h k z]

theorem transport_trace (t : transport D K i j ≠ 0) :
    ∃ k l, D i k ≠ 0 ∧ D j l ≠ 0 ∧ K k l ≠ 0 := by
  obtain ⟨l,b,c⟩ := mul_trace t
  obtain ⟨k,d,e⟩ := mul_trace b
  exact ⟨k,l,d,c,e⟩

theorem Carries.ident : Carries P P (1 : Matrix I I F) := by
  intro i j t
  by_cases h : i = j
  · rw [h]
  · exact (t (Matrix.one_apply_ne h)).elim

theorem Carries.comp (g : Carries Q R G) (d : Carries P Q D) : Carries P R (G*D) := by
  intro i j t
  obtain ⟨k,u,v⟩ := mul_trace t
  exact (d k j v).trans (g i k u)

/-! Lower bounds on cross-child contacts survive any simultaneous block transformation satisfying R.1. A child can be split into several new parts. -/
section
variable {g : I → J} {n : I → U} {d : J → ℤ}

def Internal (g : I → J) (D : Matrix I I F) := ∀ i k, D i k ≠ 0 → g i = g k

theorem Internal.comp (r : Internal g G) (l : Internal g D) : Internal g (G*D) := by
  intro i j t
  obtain ⟨k,a,b⟩ := mul_trace t
  exact (r i k a).trans (l k j b)

end

/-! A start with a prescribed release time cannot touch an unreleased block at equality. Cross-child contact is tested on the full transported table, so the earlier side may already have merged. -/
section
variable {d : I → ℤ} {α t u T : ℤ}

def Separated (d P : I → ℤ) (K : Matrix I I F) :=
  ∀ i j, d i ≠ d j → K i j ≠ 0 → |d i-d j| ≤ P i + P j

def Timed (d P : I → ℤ) (α : ℤ) (x : I → F) :=
  ∀ i, x i ≠ 0 → α + d i ≤ P i

def Late (d : I → ℤ) (t : ℤ) (D : Matrix I I F) :=
  ∀ i j, D i j ≠ 0 → (t < d i ∨ t < d j) → d i = d j

structure Delayed (d P : I → ℤ) (t : ℤ) (Q : I → ℤ) (D : Matrix I I F) : Prop where
  lower : ∀ i j, D i j ≠ 0 → P j - max 0 (t-d j) ≤ Q i
  localize : Late d t D

theorem Delayed.initial (l : Internal d D) (v : Carries P Q D) :
    Delayed d P 0 Q D :=
  ⟨fun i j h => (sub_le_self _ (le_max_left _ _)).trans (v i j h),fun i j h _ => l i j h⟩

theorem Delayed.start (z : Delayed d P t Q D) (q : Timed d P α x)
    (b : t < d i) (v : (D *ᵥ x) i ≠ 0) : α+t < Q i := by
  obtain ⟨k,h,g⟩ := vec_trace v
  have l := z.localize i k h (.inl b)
  have y := z.lower i k h
  have p := q k g
  omega

theorem Delayed.cross (z : Delayed d P t Q D) (q : Separated d P K)
    (b : t < d i) (a : d j ≤ t) (v : transport D K i j ≠ 0) : 0 < Q i + Q j := by
  obtain ⟨k,l,g,h,f⟩ := transport_trace v
  have u := z.localize i k g (.inl b)
  have e : d l ≤ t := by
    by_contra! m
    have := z.localize j l h (.inr m)
    omega
  have w := (le_abs_self (d k - d l)).trans (q k l (by omega) f)
  have r := z.lower i k g
  have s := z.lower j l h
  omega

end

end NR53.Repair
