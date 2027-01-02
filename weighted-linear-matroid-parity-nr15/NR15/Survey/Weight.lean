import NR15.Span.Count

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


def total (p : Scale) (n : ℕ) := mass p (Set.univ : Set (Fin n))

def clipped (p : Scale) (S : Set (Fin n)) := min (mass p S) p.2.2

def creditAt (p : Scale) (S : Set (Fin n)) :=
  if mass p S ≤ p.2.2 then total p n else total p n * p.2.2 / mass p S

theorem cap_value (p : Scale) (S : Set (Fin n)) :
    creditAt p S ≤ total p n := by
  rw [creditAt]
  split
  · exact le_rfl
  next h =>
    exact Nat.div_le_of_le_mul ((Nat.mul_le_mul_left _ (le_of_not_ge h)).trans_eq (mul_comm ..))

theorem cap_mul (p : Scale) (S : Set (Fin n)) :
    mass p S * creditAt p S ≤ total p n * p.2.2 := by
  rw [creditAt]
  split
  next h => rw [mul_comm]; exact Nat.mul_le_mul_left _ h
  exact Nat.mul_div_le ..

theorem cap_cover (p : Scale) (S : Set (Fin n)) :
    total p n * clipped p S ≤ 2 * (mass p S * creditAt p S) := by
  rw [creditAt,clipped]
  split
  next h => rw [min_eq_left h,mul_comm (mass p S)];omega
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    by_cases e : p.2.2 = 0
    · simp [e]
    have a : mass p S ≤ total p n := monotone (Set.subset_univ _)
    have a₀ := Nat.le_mul_of_pos_right (total p n) (Nat.pos_of_ne_zero e)
    have b := Nat.mod_lt (total p n * p.2.2) (show 0 < mass p S by omega)
    have v := Nat.mod_add_div (total p n * p.2.2) (mass p S)
    have k := Nat.div_pos (a.trans a₀) (by omega)
    have r := Nat.le_mul_of_pos_right (mass p S) k
    omega

def reduced (p : Scale) (X : List (Fin n)) (y : Ridge.Layer n) :=
  if ∃ j ∈ X, j ∈ y.2 then 0 else creditAt p y.2

theorem reduced_le (p : Scale) (X : List (Fin n)) (y : Ridge.Layer n) :
    reduced p X y ≤ total p n := by
  rw [reduced]
  split
  · exact Nat.zero_le _
  exact cap_value _ _


end NR15.Volume
