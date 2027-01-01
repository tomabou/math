import FastLDMI.DTree.Order

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Collecting constants for one node -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}

variable {z : Heads g} {ψ : R → V} {k : I}
variable {post : Post g K} {fee : Fee g K} {ask : Children g K} [DecidableEq K]
    {M : ℕ} {U : ℝ} {A : LDMI.Mat (Slots T I R) K}
    {u : Index I} {v : Index V} {o : Index (Axes T I)}


def stageFee (U : ℝ) (n A M t k : ℕ) :=
  U * ((4000*(n+1)*(A+n+1+M*(t+k+1)):ℕ):ℝ)

def prepareFee (i n A : ℕ) :=
  (35+45*i)+(9+41*i+22*A)+140*(n+1)^2+44

theorem gross {i n h o k t r A M : ℕ} {U : ℝ}
    (x : 1 ≤ U) (a : i ≤ n) (b : o ≤ n) (c : h ≤ A) (d : r ≤ k) :
    prepareFee i n A + chainFee U n A M o h t k r ≤ stageFee U n A M t k := by
  let z := prepareFee i n A + 57 + termCost o h + (45+(64+118*h)*n)
  have y : (z:ℝ) ≤ U*(z:ℝ) := le_mul_of_one_le_left (by positivity) x
  have w : z + 2*(100*(n+1)*(n+1+M*(t+2*k))) + 2000*(n+1)*(A+1+M*r) ≤
      4000*(n+1)*(A+n+1+M*(t+k+1)) := by
    have j : o*h ≤ n*A := Nat.mul_le_mul b c
    have e : h*n ≤ A*n := Nat.mul_le_mul_right _ c
    have f : 2000*(n+1)*(A+1+M*r) ≤ 2000*(n+1)*(A+1+M*k) := by gcongr
    unfold z prepareFee termCost
    nlinarith [Nat.zero_le (n*A),Nat.zero_le (M*k),Nat.zero_le (n*M*k),
      Nat.zero_le (n*M*t),Nat.zero_le (M*t)]
  have y' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr w) (zero_le_one.trans x)
  rw [chainFee,startFee,debit,stageFee]
  unfold z at y y'
  push_cast at y y' ⊢
  linarith only [y,y']

omit [DecidableEq I] [DecidableEq T] [DecidableEq V] [DecidableEq R] [Fintype V] in
theorem fits (u : Index I) (o : Index (Axes T I)) (p : Layout g T R) :
    u.len ≤ p.slots.len ∧ o.len ≤ p.slots.len := by
  simp only [Index.length,Slots,Axes,Fintype.card_sum]
  omega

omit [DecidableEq T] [DecidableEq R] [DecidableEq V] [Fintype T] [Fintype R] in
theorem child_le (p : Layout g T R) (j : I) :
    (p.rows j).len ≤ Fintype.card V :=
  (single_le_sum (f:=fun i => (p.rows i).len) (by simp) (mem_univ j)).trans
    (rows_len p).le

end Online

end
end FastLDMI.DTree
