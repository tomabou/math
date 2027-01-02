import NR15.Avenue.Line

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Avenue

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}


def appeal (κ : Archive F (Fin n)) (f : ℕ → ℕ) (a b : Deck F n) (L : List (Stroke F n))
    (i : Fin n) (l r : ℕ) :=
  Height.surcharge κ (selected f a b L i l r) (shift f a b L i l r)

def reach (a : Deck F n) (π : Fin n → ℤ) (i : Fin n) (l r : ℕ) (q : ℤ) :=
  (Ico l r).filter (fun d => Mouth.key a π i d = q)

namespace Line
variable (q : Line κ a b L χ π ρ i g f X l r)
include q

theorem match_price (p : ℤ) (y : d ∈ Ico l r) (b₀ : Mouth.key a π i d = p) :
    Height.call κ (shift f a b L i l r) p (slot f a b L i d) = 1 := by
  rw [Height.call,q.price y,← b₀,q.eqn (q.live _ y),add_sub_cancel_right,Height.meet]
  exact ite_eq_left ⟨le_rfl,by linarith [(q.area (q.live _ y)).2]⟩

theorem cover (p : ℤ) : #(reach a π i l r p) ≤ 4 + appeal κ f a b L i l r := by
  have e := Height.covers κ (selected f a b L i l r) (shift f a b L i l r) p
  rw [Height.hits,selected,sum_image q.inj] at e
  have y : ((reach a π i l r p).card:ℤ) ≤ 4 + (appeal κ f a b L i l r:ℤ) := by
    refine le_trans ?_ e
    rw [show ((reach a π i l r p).card:ℤ) =
        ∑ _ ∈ reach a π i l r p, (1:ℤ) by simp,reach,sum_filter]
    refine sum_le_sum ?_
    intro k y
    split
    next m => exact (q.match_price _ y m).symm.le
    exact (Height.meet_bound ..).1
  omega

end Line


end NR15.Avenue
