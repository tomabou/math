import FastLDMI.Window.Bound.Capital

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Bound
open Cost
variable {X : Sheet V K} {E₁ : Data V K} {z₁ : Trace V} {w₁ : V → Record V} {q₁ : V → ℤ}

variable (a₀ : Before C z E D g w) (x₀ : Checkpoint C z E M q c p κ s t y w g keep X)
  (a₁ : After D t X g m q E₁ z₁ w₁ q₁)

include a₀ x₀ a₁

private theorem settle :
    1+(lost z t).card+spent C z+mergers D t+(size t-size s)+work C z E D s t+
      3*(2*(fresh C z E s t).card+(light D keep).card)+tickets E₁ z₁ ≤
        tickets E z + 12*reopens E D C z keep := by
  have r := lost_le x₀
  have u := fresh_le x₀
  have f := inserts_le x₀
  have g := count x₀ a₁
  have h := bill a₀ x₀ a₁
  have l := reduction x₀ a₁
  have w := card_le_univ (live z₁)
  have v := card_le_univ (solid E₁ z₁)
  simp only [tickets,reopens,work]
  omega

omit a₀ x₀ a₁ in
private theorem bring {a b c d e f g n p q : ℕ}
    (r : a+b+c ≤ d+3*n*e) (s : f+g+3*e+p ≤ q) :
    (n+1)*f+b+c+(n+1)*g+(a+(n+1)*p) ≤ d+(n+1)*q := by
  have h := Nat.mul_le_mul_left (n+1) s
  simp only [mul_add,mul_left_comm (n+1) 3] at h
  have w : 3*n*e ≤ 3*((n+1)*e) := by rw [mul_assoc];gcongr;omega
  omega

/-- The balance term charges every old comparison at most once.
The remaining units are paid at roots which open or merge, or when
an old pin becomes a lasting full group. -/
theorem account (o : Main E) :
    Cost.span C z D q s t (headCut C y keep w) +
      (Fintype.card V+1)*work C z E D s t + reserve E₁ z₁ w₁ q₁ ≤
    reserve E z w q + 12*(Fintype.card V+1)*reopens E D C z keep := by
  have h := bring (amortize a₀ x₀ a₁ o) (settle a₀ x₀ a₁)
  rw [mul_add (Fintype.card V+1) (tickets E z),
    mul_left_comm (Fintype.card V+1) 12,← add_assoc (balance E z w q)] at h
  rw [mul_assoc 12]
  exact h

end Bound

end
end FastLDMI.Gliding
