import FastLDMI.Tier.Tiny.Run

/-! # Summing the variable charges over root labels -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}

variable {δ : ℤ} {w w' : Work V K} {R : Matrix V V K} {l : List V}
    {E : Matrix (V ⊕ V) V K} {g : V → V} {S : Finset V}

variable {alg : FastLDMI.Small.Patch V (V ⊕ V) K} {t : ℕ}


open Pulse

theorem total_parts (g : V → V) (D : Finset V) :
    ∑ h, (D ∩ area g h).card = D.card := by
  have b (h : V) : D ∩ area g h = D.filter fun i => g i = h := by
    ext i; simp
  simp_rw [b]
  exact (card_eq_sum_card_fiberwise (s:=D) (f:=g) (t:=univ) fun _ _ => mem_univ _).symm

theorem total_roots (g : V → V) : ∑ h, (area g h).card = Fintype.card V := by
  simpa using total_parts g univ

def cap (t n m d : ℕ) := 700*(n+1)^2 + 5*t*n*m*d

theorem allowance_bound (v : Fintype.card V ≤ n) (g : V → V) (D : Finset V) :
    20 + 100*(n+1)^2 + ∑ h, (allowance t n m D g h + 7) ≤ cap t n m D.card := by
  simp only [allowance,cap,costWrite,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,← mul_sum,total_roots,total_parts]
  have u := Nat.mul_le_mul_left n v
  linarith [Nat.zero_le (n*n)]

end
end FastLDMI.Tier.Tiny
