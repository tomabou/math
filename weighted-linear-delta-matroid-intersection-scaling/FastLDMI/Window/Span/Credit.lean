import FastLDMI.Window.Span.Replenish

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace SpanRun
open Cruise
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}
variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

variable {E E' : Data (H V) K} {α η ξ : H V} {r₀ : H V → Record (H V)}
  {a₁ a₂ : Papers (H V) K} {C₁ C₂ : Clerk (H V) K} {p₀ : Bank (H V) K}
  {ρ : V → V → Result K}

variable [DecidableEq K]

variable (w : InForce x a t c a₁.trace)
    (p : Route P Y t c θ x a f l y M)
    (e : Calm x a) (e₀ : Respects (-x.q) x.q x.B)
    (u₁ : 0 ≤ l) (j₁ : Promised (display x t) a₁ x t F r (Reporter.tariff b))
    (b₀ : Motor.Probes ρ y.B (Carry.price b))

include w p u₁

theorem decrease (h₀ : a₁.trace.on α) :
    augmented y.q (c-l) α + augmented y.q (c-l) η ≤
      augmented x.q c α + augmented x.q c η := by
  have m₁ : augmented y.q (c-l) α = augmented x.q c α - l := by
    rcases α with i|i
    · simp [augmented,p.pricesEq,prices,(w.live _).mp h₀,sub_eq_add_neg]
    exact (w.blank i h₀).elim
  have m₂ : augmented y.q (c-l) η ≤ augmented x.q c η + l := by
    rcases η with i|i
    · simp [augmented,p.pricesEq,prices]
      rcases velocity_cases x.m a i with h|h|h <;> rw [h] <;> simp <;> omega
    simp [augmented]
  omega

theorem useLess (n : Bound.Credit (display y t) a₁.trace a₁.cache (augmented y.q (c-l)) α η) :
    Bound.Credit (display x t) a₁.trace a₁.cache (augmented x.q c) α η := by
  have d := decrease (η:=η) w p u₁ n.1
  refine ⟨n.1,?_⟩
  rcases n.2 with h|⟨h,n₁⟩
  · exact .inl (lt_of_lt_of_le h d)
  rcases d.eq_or_lt with b|b
  · have k : (display y t).hub = (display x t).hub := by simp [display,problem,p.names]
    unfold Bound.Available at n₁
    rw [solid_eq p.names,k] at n₁
    exact .inr ⟨b.symm.trans h,n₁⟩
  exact .inl (h.symm ▸ b)

theorem balance :
    Bound.balance (display y t) a₁.trace a₁.cache (augmented y.q (c-l)) ≤
    Bound.balance (display x t) a₁.trace a₁.cache (augmented x.q c) := by
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro j _
  classical
  rw [Bound.bit_eq,Bound.bit_eq]
  split
  · rename_i h
    rw [if_pos (useLess w p u₁ h)]
  exact Nat.zero_le _

end SpanRun

end
end FastLDMI.Gliding
