import NR15.Volume.Sum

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


def crossing (a : Deck F n) (i : Fin n) (E : Finset ℕ) (j : Fin n) :=
  E.filter fun d => j ∈ zone a d i

theorem integrate (p : Scale) (a : Deck F n) (i : Fin n) (E : Finset ℕ) :
    ∑ d ∈ E, mass p (zone a d i) = weigh p (fun j => #(crossing a i E j)) := by
  calc
    _ = ∑ d ∈ E, ∑ j, if j ∈ zone a d i then value p j.val else 0 := by
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter,mass]
      congr 1
      ext j
      simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      rfl

theorem bill (s₀ : ∀ d ∈ E, p.2.2 < mass p (zone a d i))
    (e : ∀ j, #(crossing a i E j) ≤ g j) : p.2.2 * #E ≤ weigh p g := by
  have z := calc
    p.2.2 * #E = ∑ _d ∈ E, p.2.2 := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ d ∈ E, mass p (zone a d i) := sum_le_sum fun d v => (s₀ d v).le
    _ = _ := integrate p a i E
  exact z.trans (mono e)

theorem zone_same (w : j ∈ zone a d i) :
    point a j d = point a i d := by
  rw [Ridge.point,Ridge.point,zone,zone,w.2]


end NR15.Volume
