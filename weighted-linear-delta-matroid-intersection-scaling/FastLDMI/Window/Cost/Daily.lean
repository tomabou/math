import FastLDMI.Window.Cost.Anchor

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

namespace Cost

private theorem tally {a b c d e f j l n u s t r y z : ℕ}
    (x₀ : u ≥ 1000)
    (x₁ : l ≤ u*(13*n+(a+n*b)+700000010*(n+1)*c))
    (x₂ : y ≤ 8*n+n*(4*s+6*d)+a) (x₃ : s ≤ 2*c)
    (x₄ : z ≤ 8*n+n*(2*e+4*d)+a)
    (x₅ : j ≤ 5*n+n*c+f) (x₆ : t ≤ n) :
    500*(n+1)+r+l+u*(n+n+1+t+y+j+(4*(n+1)+n*e+z)) ≤ r+u*1000000000*
      ((n+1)*(1+b+c+d+e)+a+f) := by
  have q := Nat.add_le_add_right x₀ 0
  have h : 500*(n+1) ≤ u*(n+1) := Nat.mul_le_mul_right _ (by omega)
  have k : 500*(n+1)+r+l+u*(n+n+1+t+y+j+(4*(n+1)+n*e+z)) ≤
      r+u*((n+1)+(13*n+(a+n*b)+700000010*(n+1)*c)+(n+n+1+t+y+j+(4*(n+1)+n*e+z))) := by
    conv => rhs; rw [mul_add u,mul_add u]
    omega
  refine k.trans ?_
  rw [mul_assoc u]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have w := Nat.mul_le_mul_left n x₃
  ring_nf at x₂ x₄ x₅ w ⊢
  omega

def price (κ : ℕ) := unit κ*1000000000

def span (C : Clerk V K) (z : Trace V) (D : Data V K) (q : V → ℤ)
    (s t : State V K) (cut : V → ℕ) :=
  (Fintype.card V+1)*(1+(lost z t).card+spent C z+mergers D t+(size t-size s)) +
    (pairs q t).card + ∑ j, dormant D s q cut j

theorem today {X : Sheet V K} (x : Checkpoint C z E M q c p κ s t y w g keep X)
    (v : Draft C z κ) (k : V → ℕ) :
    let N := Fintype.card V
    priceOf C z D q κ (C.sumOpen z) (3*N+C.sumOpen z) s t k ≤
      setupT N + price κ*span C z D q s t k := by
  obtain ⟨_,_,_,a⟩ := x.prior
  have o : size s ≤ Fintype.card V := by have := todo s;omega
  exact tally (minimum κ) (v.fees q x.final.persists) (early x (C.sumOpen z))
    v.mass (late x) (delay_le a.book s q k) o

end Cost

end
end FastLDMI.Gliding
