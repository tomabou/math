import FastLDMI.Odd.Forest

/-!
# Deterministic simultaneous odd restrictions (P3)

An individual request is a support mask and a border column.
Supports may repeat and may be empty. The family must be laminar.
Both estimates pay for one and the same computation, including
returning the actual physical response rows in the input order.

Use Labels.line with BranchChart.line or trial_line for input
validity, and Labels.gives with response_row or trial_row to read
the quotient comparison in the appropriate basis.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}
variable {P : Problem K d p} {q : Fin (p+1)} {s : Seed} {bank : Bank}
   {X : Solutions K d p} {g : Fin m → Fin d}

variable {u N : ℕ} {gk : Kernels} {ε S T D₁ C : ℝ}
open Scaling

def service (B C ε : ℝ) (N : ℕ) := 1024+2*(512+tariff B C ε N)*(bits N+1)

theorem service_le {M : ℕ} (a : 0 < u) (e : d ≤ N) (p r : ℕ) :
    forestPrice (tariff D₁ C ε N) N u M d p r ≤
      service D₁ C ε N*N*(u*(p+1)+M*r) := by
  have h : p+1 ≤ u*(p+1)+M*r := (Nat.le_mul_of_pos_left _ a).trans (Nat.le_add_right _ _)
  let y := u*(p+1)+M*r
  have l : u*(2*p)+M*(r*(bits d+1)) ≤ 2*(bits N+1)*y := by
    have z := Nat.mul_le_mul_left (M*r) (Nat.add_le_add_right (bits_mono e) 1)
    unfold y
    have a₁ := Nat.le_mul_of_pos_left (u*(2*p)) (Nat.succ_pos (bits N))
    have a₂ := Nat.zero_le (u*bits N)
    have a₃ := Nat.zero_le (M*r*(bits N+1))
    nlinarith
  unfold forestPrice Group.work
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ l)).trans ?_
  unfold y service
  exact le_of_eq (by ring)

variable [DecidableEq K]

theorem forest_thin {M : ℕ} (h : Realizes gk ε S T D₁ C) (t : Group.Family P)
    (a : p ≤ N) (f : d+2 ≤ N) (U : Finset (Fin d)) (s₀ : ∀ i, mask (P.sets i) ⊆ U)
    (w : N ≤ M^2) :
    P.Gives (forest gk.wide gk.menu P).value ∧
    (forest gk.wide gk.menu P).cost ≤ service D₁ C ε N*N*(p+1+2*M*U.card) := by
  obtain ⟨x,z⟩ := (Group.thin K h w (by omega)).forest t a f U s₀
  have b := z.trans (service_le (by decide) (by omega) p U.card)
  rw [Nat.one_mul] at b
  exact ⟨x,b⟩

theorem forest_wide (h : Realizes gk ε S T D₁ C) (t : Group.Family P)
    (a : p ≤ N) (f : d+2 ≤ N) (U : Finset (Fin d)) (s₀ : ∀ i, mask (P.sets i) ⊆ U)
    (w : N ≤ u^4) :
    P.Gives (forest gk.wide gk.menu P).value ∧
    (forest gk.wide gk.menu P).cost ≤ service D₁ C ε N*N*((p+1+U.card)*u) := by
  have y : 0 < u := by by_contra! b; simp [show u = 0 by omega] at w; omega
  obtain ⟨x,z⟩ := (Group.wide K h w (by omega)).forest t a f U s₀
  have b := z.trans (service_le y (by omega) p U.card)
  rw [show u*(p+1)+u*U.card = (p+1+U.card)*u by ring] at b
  exact ⟨x,b⟩

end
end FastLDMI.Odd
