import NR53.RepairSupport

/-! R.6 across a whole event. Even when a release time falls strictly inside the interval, the old static decomposition stays in force up to the endpoint. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair
open Matrix Finset Skew
variable {F I J U : Type} [Field F] [Fintype I] [DecidableEq I]
  {P Q R : I → ℤ} {D G K M : Matrix I I F} {x y : I → F} {i j : I} {a b : ℤ}
variable {d : I → ℤ} {α t u T : ℤ}

def Isolated (d Q : I → ℤ) (a : ℤ) (M : Matrix I I F) (x : I → F) (t : ℤ) :=
  (∀ i, t < d i → x i ≠ 0 → a+t < Q i) ∧
    ∀ i j, t < d i → d j ≤ t → M i j ≠ 0 → 0 < Q i + Q j

structure Event (d Q : I → ℤ) (a : ℤ) (M : Matrix I I F) (x : I → F)
    (t u : ℤ) (R : I → ℤ) (G : Matrix I I F) : Prop where
  elapsed : t ≤ u
  speed : ∀ i j, G i j ≠ 0 → Q j - (u-t) ≤ R i
  still : Isolated d Q a M x t → Late d t G ∧
    ∀ i j, t < d j → G i j ≠ 0 → Q j ≤ R i

theorem Delayed.step (z : Delayed d P t Q D) (q : Separated d P K) (l : Timed d P α x)
    (v : Event d Q α (transport D K) (D *ᵥ x) t u R G) :
    Delayed d P u R (G*D) := by
  obtain ⟨g,h⟩ := v.still ⟨fun _ => z.start l,fun _ _ => z.cross q⟩
  have e := v.elapsed
  constructor
  · intro i j b
    obtain ⟨k,a,c⟩ := mul_trace b
    have w := z.lower k j c
    by_cases r : t < d j
    · have y := z.localize k j c (.inr r)
      have m := h i k (by omega) a
      omega
    · have := v.speed i k a
      omega
  · intro i j b f
    obtain ⟨k,a,c⟩ := mul_trace b
    rcases f with r | r
    · have y := g i k a (.inl (e.trans_lt r))
      have l' := z.localize k j c (.inl (by omega))
      exact y.trans l'
    · have y := z.localize k j c (.inr (e.trans_lt r))
      have l' := g i k a (.inr (by omega))
      exact l'.trans y

end NR53.Repair
