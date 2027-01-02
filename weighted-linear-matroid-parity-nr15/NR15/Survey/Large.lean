import NR15.Survey.Charge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Volume

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}
variable {K V J U : ℕ} {δ : ℝ}


variable {S J₀ : Set (Fin n)} {z : Ridge.Layer n}
open NR15.Descent NR15.Ascent


def largeAt (p : Scale) (S : Set (Fin n)) (X : List (Fin n)) (e : Stroke F n) (i : Fin n) :=
  if missed (placed p S) X (point e.right i 0) ∧ e.rise i = 1 then
    creditAt p (zone e.right 0 i) else 0

theorem heavy_one (p : Scale) (S : Set (Fin n)) (X : List (Fin n)) (e : Stroke F n)
    (c : ∀ i ∉ S, e.rise i = 0) (i : Fin n) :
    mass p S * largeAt p S X e i ≤
    if i ∈ S then 2 * (total p n * p.2.2) * bare (placed p S) X e else 0 := by
  rw [largeAt]
  split
  next h =>
    have w : i ∈ S := Classical.byContradiction (fun z => by have := c i z;have := h.2;omega)
    have g : bare (placed p S) X e = 1 := by unfold bare;exact ite_eq_left ⟨i,h.2,h.1⟩
    have y : (mass p S + 1) / 2 < mass p (zone e.right 0 i) := h.1.1
    rw [ite_eq_left w,g,mul_one]
    exact (Nat.mul_le_mul_right _ (show mass p S ≤ 2 * mass p (zone e.right 0 i) by omega)).trans
      (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (cap_mul _ _))
  simp

theorem heavy (p : Scale) (S : Set (Fin n)) (X : List (Fin n)) (e : Stroke F n)
    (c : ∀ i ∉ S, e.rise i = 0) (q : 0 < mass p S) :
    weigh p (largeAt p S X e) ≤ 2 * (total p n * p.2.2) * bare (placed p S) X e := by
  apply Nat.le_of_mul_le_mul_left _ q
  rw [←sum_set p S (2 * (total p n * p.2.2) * bare (placed p S) X e)]
  apply le_trans _ (mono (fun i => heavy_one p S X e c i))
  rw [weigh,weigh,mul_sum]
  exact le_of_eq (sum_congr rfl (fun _ _ => mul_left_comm ..))

theorem single (p : Scale) (S : Set (Fin n)) (X : List (Fin n)) (e : Stroke F n)
    (w : e.Valid) (i : Fin n) :
    credits p X [e] i ≤ total p n * (if mass (placed p S) (point e.right i 0).2 ≤
      (placed p S).2.2 then e.rise i else 0) + largeAt p S X e i := by
  rw [credit_one w,reduced,largeAt]
  have u := w.up.one i
  by_cases a : e.rise i = 0
  · simp [a]
  have c : e.rise i = 1 := by omega
  simp only [c,mul_one,and_true]
  by_cases g : mass (placed p S) (point e.right i 0).2 ≤ (placed p S).2.2
  · rw [ite_eq_left g,mul_one]
    split
    · exact Nat.zero_le _
    exact (cap_value _ _).trans (Nat.le_add_right ..)
  rw [ite_eq_right g,mul_zero,zero_add]
  split
  · exact Nat.zero_le _
  next z =>
    rw [ite_eq_left (show missed (placed p S) X (point e.right i 0) from ⟨lt_of_not_ge g,z⟩)]
    exact le_rfl


end NR15.Volume
