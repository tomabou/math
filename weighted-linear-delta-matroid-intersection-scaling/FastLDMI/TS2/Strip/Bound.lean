import FastLDMI.TS2.Strip.Limit

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}

open Dag Coordinates
variable [Fintype I] [DecidableEq I] [DecidableEq K]
variable {p : Rig I V} {P : List (Site V K)} {R : Bank I V K} {l m o : ℕ}
variable {N C b : ℕ} {ε H : ℝ}

theorem unit_le (g : Limit p K N C) : p.unit K ≤ coefficient C p.l*N*p.T^2 := by
  have x : 200+48*p.k+7*DNS.rate p.l*p.n ≤ 400*N+7*DNS.rate p.l*N :=
    Nat.add_le_add (by have := g.rows;have := g.positive;omega)
      (Nat.mul_le_mul_left _ g.axes)
  have q : p.T ≤ p.T^2 := by rw [sq];exact Nat.le_mul_of_pos_right _ g.pos
  have b := envelope g
  unfold coefficient Rig.unit
  linarith only [b,Nat.mul_le_mul q x]

theorem quotient (g : Limit p K N C) :
    p.unit K*(p.l+1)*p.n / p.T ≤ coefficient C p.l*(p.l+1)*N^2*p.T := by
  apply Nat.div_le_of_le_mul
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (unit_le g)) g.axes).trans ?_
  exact le_of_eq (by ring)

theorem total_le (g : Limit p K N C) : total p K ≤ rate C p.l*N^2*p.T := by
  have v := g.rows
  have d := g.axes
  have q := g.positive
  have h := g.pos
  have a : p.k*(58+200*p.n) ≤ N*(258*N) := by gcongr;omega
  have b : N ≤ N^2 := by rw [sq];exact Nat.le_mul_of_pos_right _ q
  have t : N^2 ≤ N^2*p.T := Nat.le_mul_of_pos_right _ h
  have u := quotient g
  unfold total charge rate
  linarith only [v,q,a,b,t,u]

theorem bounded (g : Limit p K N C) (w : ∀ q, Whole h (U q)) (c : Clean h B univ)
    (f : V → K) :
    let X := sweep p h B U f
    (∀ q, Signal B (U q) f (X.val q) ∧ Supp (U q) (X.val q)) ∧
      X.time ≤ rate C p.l*N^2*p.T := by
  obtain ⟨u,v⟩ := sweep_ok g.toGood w c f
  exact ⟨u,v.trans (total_le g)⟩

end Strip

end
end FastLDMI.TS2
