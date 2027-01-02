import NR15.Survey.Weight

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


def credits (p : Scale) (X : List (Fin n)) (L : List (Stroke F n)) (i : Fin n) :=
  ((losses (Ridge.reverse L) i).map (reduced p X)).sum

def payments (p : Scale) (X : List (Fin n)) (L : List (Stroke F n)) :=
  weigh p (credits p X L)

theorem credits_add (p : Scale) (X : List (Fin n)) (L₁ L₂ : List (Stroke F n)) :
    payments p X (L₁++L₂) = payments p X L₁ + payments p X L₂ := by
  unfold payments
  rw [← plus]
  congr 1
  ext i
  simp [credits,losses,Ridge.reverse,add_comm]

theorem credit_one (q : r₀.Valid) (p : Scale) (X : List (Fin n)) (i : Fin n) :
    credits p X [r₀] i = reduced p X (point r₀.right i 0) * r₀.rise i := by
  have h : r₀.rise i = 0 ∨ r₀.rise i = 1 := by have := q.up.one i; omega
  rcases h with h|h <;> simp [credits,losses,Ridge.reverse,vanished,Ridge.strip,Stroke.rev,h,List.range_succ]

theorem present (q : Trail a b L) (p : Scale) (X : List (Fin n)) (i : Fin n) :
    ∑ d ∈ range (future b L i), reduced p X (point b i d) ≤ credits p X L i := by
  rw [eq_future q]
  have w := List.Sublist.sum_le_sum ((q.rev.charge i).map (reduced p X)) (fun _ _ => Nat.zero_le _)
  rw [Ridge.strip,List.map_map] at w
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range] at w
  exact w

theorem sum_set (p : Scale) (S : Set (Fin n)) (k : ℕ) :
    weigh p (fun i => if i ∈ S then k else 0) = mass p S * k := by
  simp only [weigh,mass,mul_ite,mul_zero,← sum_filter,sum_mul]
  congr 1
  ext; simp


end NR15.Volume
