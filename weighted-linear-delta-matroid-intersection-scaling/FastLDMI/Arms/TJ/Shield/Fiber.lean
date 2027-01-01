import FastLDMI.Arms.TJ.Extended

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

variable {j₀ : ℤ}

/-- A scalar grade on every nonzero coordinate. -/
def Fiber (s : Finset V) (Q : V → ℤ) (j : ℤ) (x : V → K) :=
  ∀ i ∈ s, x i ≠ 0 → Q i = j

def retain (Q : V → ℤ) (j : ℤ) (r : V → K) (i : V) : K :=
  if Q i = j then r i else 0

theorem Fiber.mono (p : Fiber s Q j₀ x) : Mono s Q x :=
  fun _ m n _ u w => (p _ m n).trans (p _ u w).symm

theorem Fiber.diff (p : Fiber s Q j₀ x) (t : Fiber s Q j₀ y) (a : K) :
    Fiber s Q j₀ (x - a • y) := by
  intro i m n
  by_cases b : x i ≠ 0
  · exact p i m b
  apply t i m
  intro d
  simp [d,not_not.mp b] at n

theorem Fiber.dot (p : Fiber s Q j₀ x) (t : Supp s x) (r : V → K) :
    retain Q j₀ r ⬝ᵥ x = r ⬝ᵥ x := by
  apply sum_congr rfl
  intro i _
  by_cases e : x i = 0
  · simp [e]
  rw [retain,if_pos (p i (Classical.byContradiction fun n => e (t i n)) e)]

theorem mono_retain (m : Mono s Q x) (u : Supp s x)
    (v : retain Q j₀ r ⬝ᵥ x ≠ 0) : Fiber s Q j₀ x := by
  obtain ⟨i,_,h⟩ := exists_ne_zero_of_sum_ne_zero v
  have e := right_ne_zero_of_mul h
  have n : i ∈ s := Classical.byContradiction fun n => e (u i n)
  have z : Q i = j₀ := Classical.byContradiction fun b => left_ne_zero_of_mul h (if_neg b)
  exact fun j l y => (m j l y i n e).trans z

theorem off_retain (m : Mono s Q x) (u : Supp s x)
    (e : r ⬝ᵥ x = 0) (j : ℤ) : retain Q j r ⬝ᵥ x = 0 := by
  by_contra h
  exact h (((mono_retain m u h).dot u r).trans e)

theorem deg_of (m : Mono s Q x) (u : Supp s x)
    (e : r ⬝ᵥ x ≠ 0) : ∃ j, Fiber s Q j x := by
  obtain ⟨i,_,h⟩ := exists_ne_zero_of_sum_ne_zero e
  have z := right_ne_zero_of_mul h
  have n : i ∈ s := Classical.byContradiction fun n => z (u i n)
  exact ⟨Q i,fun _ m' n' => m _ m' n' _ n z⟩

end Shield

end
end FastLDMI.Arms.TJ
