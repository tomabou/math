import FastLDMI.Crossing.Fee

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


open Harvest
variable {m : Node k V → Node k V} {w : Unroll.Path P U s}

def weight (w : Unroll.Path P U s) (m : Node k V → Node k V) (Z : Finset V) (n : Fin (k+1)) :=
  ∑ i ∈ live m Z n, ((w.x n.val).q i + 1)

def loss (w : Unroll.Path P U s) (m : Node k V → Node k V) (Z : Finset V) (a : Fin k) :=
  weight w m Z a.castSucc - weight w m Z a.succ

def drift (w : Unroll.Path P U s) (m : Node k V → Node k V) (Z : Finset V) (a : Fin k) :=
  ∑ i ∈ depart m Z a.castSucc, ((w.x a).q i - (w.x a).q (target m a.castSucc i))

def balance (s : Fin k → Event V K) (R : Finset V) (a : Fin k) : ℤ :=
  (R ∩ (s a).scope).card - if (s a).hub ∈ R then 2 else 0

variable (w : Unroll.Path P U s)
include w in
theorem positive (a : Fin k) : 0 < (s a).len := by
  have := (w.step a).length
  omega

theorem branch_cost (R : Finset V) (a : Fin k) :
    ∑ i ∈ R, ((w.x (a.val+1)).q i + 1) =
      (∑ i ∈ R, ((w.x a).q i + 1)) - balance s R a * (s a).len := by
  have u (i : V) : (w.x (a.val+1)).q i + 1 =
      ((w.x a).q i + 1) - (if i ∈ (s a).scope then (s a).len else 0) +
        if i = (s a).hub then 2 * (s a).len else 0 := by
    rw [(w.step a).price]
    by_cases t : i = (s a).hub
    · subst i; simp [(w.step a).hub]; omega
    simp only [if_neg t]
    split <;> omega
  simp only [u,sum_add_distrib,sum_sub_distrib,sum_ite_eq']
  rw [← sum_filter,show R.filter (· ∈ (s a).scope) = R ∩ (s a).scope by ext; simp]
  simp only [sum_const,nsmul_eq_mul,balance,sub_mul]
  split <;> omega

namespace Pass
variable {w} (r : Pass w Z m)
include r

theorem balance_nn (z : Stable P.mate Z) (a : Fin k) :
    0 ≤ balance s (live m Z a.succ) a := by
  rw [balance]
  split
  next h =>
    have c : (live m Z a.succ ∩ (s a).scope).Nonempty := ⟨_,mem_inter.mpr ⟨h,(w.step a).hub⟩⟩
    have := card_pos.mpr c
    have := r.even_live z a
    omega
  omega

theorem event_eq (a : Fin k) :
    loss w m Z a = (∑ i ∈ joined m Z a.castSucc, (w.x a).q i) +
      (joined m Z a.castSucc).card + drift w m Z a +
      balance s (live m Z a.succ) a * (s a).len := by
  unfold loss weight drift
  simp only [Fin.val_succ,Fin.val_castSucc]
  rw [branch_cost w,← r.sum_target a (fun i => (w.x a).q i + 1)]
  have e := sum_sdiff (f:=fun i => (w.x a).q i + 1) (joined_sub m Z a.castSucc)
  rw [← e]; unfold depart
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  omega

end Pass


end
end FastLDMI.Crossing
