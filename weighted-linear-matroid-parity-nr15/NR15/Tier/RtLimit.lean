import NR15.Tier.RrPass
import NR53.TieLabMidDescent

/-! A branch already in reach receives an eligible clock slot before its local deadline. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical Branched.Rescan.Period
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h h' : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

open Phys.Bands Branched.Rescan
variable {δ δ' f₀ f₁ : Fin n → ℕ} {x₀ x₁ : Pencil F} {S : Outline F n}
  {r : Layer F n} {m : ℕ}

def Deadlines (T R : ℕ) (h : Fin n → Pile F) (g : Fin n → Fin n)
    (color : Fin n → Bool) (f : Fin n → ℕ) :=
  ∀ i, 0 < (h i).1 → (h i).1 ≤ f i →
    ∃ j, R ≤ j ∧ j < 5*(T - f i + (h i).1) ∧ (h i).1 ≤ span T j ∧ phase j = color (g i)

def allowance (T R : ℕ) (f : Fin n → ℕ) := fun i => min (f i) (span T R)

theorem new_deadline (a : R ≤ 5*(T-m)) (e : m ≤ T) (b : Bool)
    {j : ℕ} (u : 0 < j) (v : j ≤ m) :
    ∃ k, R ≤ k ∧ k < 5*(T-m+j) ∧ j ≤ span T k ∧ phase k = b := by
  obtain ⟨k,d,r,s,n⟩ := span_soon u (v.trans e) R b
  exact ⟨_,d,by omega,s,n⟩

theorem initial_deadlines (T : ℕ) (h : Fin n → Pile F) (g : Fin n → Fin n)
    (color : Fin n → Bool) : Deadlines T 0 h g color (fun _ => T) :=
  fun _ => new_deadline (Nat.zero_le _) le_rfl _

theorem bounded (a : Cursor z T g h f₀ δ) (v : Roots root g color p h K M)
    (R : ℕ) (i : Fin n) :
    (nextLayer v (phase R) (allowance T R f₀)).hours i ≤ min (f₀ i) (span T R) := by
  have e := (a.common _ _ (v.fixed i)).1
  rw [next_rule v _ _ i (by simp [allowance,e])]
  unfold allowance
  split
  next w => exact w.2.2
  exact Nat.zero_le _

theorem Deadlines.next (u : Deadlines T R h g color f₀)
    (a : Cursor z T g h f₀ δ) (v : Roots root g color p h K M) :
    let r := nextLayer v (phase R) (allowance T R f₀)
    let h' := dropPile (scheduled h color (phase R) (allowance T R f₀)) h g
    Deadlines T (R+1) h' r.child color (balance r f₀) := by
  intro r h' i t₁ t₂
  have b : Division r h h' :=
    divide v (scheduled_select h g color (phase R) (allowance T R f₀))
  have eq : r.hours i = if color (g i) = phase R ∧ 0 < (h i).1 ∧
      (h i).1 ≤ min (f₀ i) (span T R) then (h i).1 else 0 :=
    next_rule v _ (allowance T R f₀) _ (by simp [allowance,(a.common _ _ (v.fixed i)).1])
  by_cases e : r.hours i = 0
  · obtain ⟨y,w,_⟩ := drop_closed b _ e
    change r.child i = g i at y
    have d : balance r f₀ i = f₀ i := by simp [balance,e]
    rw [w] at t₁
    rw [w,d] at t₂
    rw [w,d,y]
    obtain ⟨j,j₁,j₂,j₃,j₄⟩ := u i t₁ t₂
    refine ⟨j,?_,j₂,j₃,j₄⟩
    exact lt_of_le_of_ne j₁ (by
      rintro rfl
      rw [ite_eq_left ⟨j₄.symm,t₁,le_min t₂ j₃⟩] at eq
      exact t₁.ne' (eq.symm.trans e))
  have m := (bounded a v R i).trans (min_le_left _ _)
  change r.hours i ≤ f₀ i at m
  have v₁ := a.remaining i
  have b₁ : r.hours i = (h i).1 := by split at eq <;> first | exact eq | contradiction
  have q : 0 < (h i).1 := Nat.pos_of_ne_zero (b₁ ▸ e)
  obtain ⟨j,j₁,j₂,_⟩ := u i q (b₁ ▸ m)
  exact new_deadline (m:=balance r f₀ i) (T:=T) (by unfold balance;omega)
    (by unfold balance;omega) _ t₁ t₂

theorem Deadlines.done (u : Deadlines T (6*T) h g color f₀)
    (a : Cursor z T g h f₀ δ) (v : Roots root g color p h K M) :
    reaches z T T δ := by
  intro i d l
  apply le_trans (min_le_right _ _)
  by_contra! e
  obtain ⟨x,y⟩ := a.can v l e
  obtain ⟨j,h₁,h₂,_⟩ := u i x y
  have := a.remaining i
  omega

end NR53.Repair.Actual.Middle.Veil
