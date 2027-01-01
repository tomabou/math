import FastLDMI.TS2.Strip.Main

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

/-- The dimension cap is local.  The product coefficient may be paid
at any larger global size. -/
structure Limit (p : Rig I V) (K : Type) [Field K] (N C : ℕ) : Prop extends p.Good where
  positive : 0 < N
  axes : p.n ≤ N
  rows : p.k ≤ N
  bounded : N ≤ p.T^2
  product : TimeSplit.time p.β K p.k p.n p.n ≤ C*N*p.T^2

def coefficient (C l : ℕ) := 2000+2*C+7*DNS.rate l
def rate (C l : ℕ) := 400+coefficient C l*(l+1)

theorem limits (g : p.β.Performance ε H) (e : 0 ≤ ε) (r : 0 < N)
    (a : p.n ≤ N) (i : p.k ≤ N) (t : N ≤ b^4) (d : N*b ≤ p.T^2)
    (k : p.n ≤ 2^p.l) (h : TimeSplit.fee H ε N ≤ C) (K : Type) [Field K] :
    Limit p K N (3*C) := by
  have q : 0 < b := by by_contra! u;simp [show b = 0 by omega] at t;omega
  have n : N ≤ p.T^2 := (Nat.le_mul_of_pos_right _ q).trans d
  have o : 0 < p.T := by by_contra! u;simp [show p.T = 0 by omega] at n;omega
  refine ⟨⟨o,a.trans (n.trans (sq p.T).le),k,g.good⟩,r,a,i,n,?_⟩
  refine (TimeSplit.wide g e K r i a a t).trans ?_
  calc
    _ ≤ C*N*((3*N)*b) := by gcongr;omega
    _ = 3*C*N*(N*b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ d

theorem envelope (g : Limit p K N C) : p.bill K ≤ (1600+2*C)*N*p.T^2 := by
  have r := g.positive
  have b := g.bounded
  have i := g.rows
  have d := g.axes
  have v := g.product
  have z : 1 ≤ N*p.T^2 := Nat.mul_pos r (r.trans_le b)
  have a : p.k*(25+p.n*52) ≤ N*(77*p.T^2) := by gcongr;omega
  have x : p.n*(8+p.n*19) ≤ N*(27*p.T^2) := by gcongr;omega
  have y : p.k*(8+p.n*32) ≤ N*(40*p.T^2) := by gcongr;omega
  have w := Nat.mul_le_mul_right (600*p.T^2) (show p.k+1 ≤ 2*N by omega)
  unfold Rig.bill budget cap fee
  linarith only [z,a,x,y,v,w]

end Strip

end
end FastLDMI.TS2
