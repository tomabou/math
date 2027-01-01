import FastLDMI.Blocking.Pipe.Scalar.Replenish

/-! Enumerating site pairs is a bijection, so the total credit increase for rematerialization depends on the number of fresh columns alone. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

variable {k₀ k₁ : Keys n} {w : Screen n ℓ N V W K}

namespace Screen

variable {x₀ : Pulse n}

variable {Y₀ Y₁ : State n ℓ N} {z₀ z₁ : Pages n ℓ}

def sites (l : Layout n ℓ N) : Fin ℓ × Fin n ≃ Fin N where
  toFun u := l.site u.1 u.2
  invFun i := (l.block i,l.index i)
  left_inv := by intro u;simp
  right_inv := l.site_pair

theorem allowances (l : Layout n ℓ N) (H : Finset (Fin N)) (c : ℕ) :
    (∑ j : Fin ℓ, ∑ i : Fin n, if l.site j i ∈ H then c else 0) = c*H.card := by
  have a := (sites l).sum_comp (fun i => if i ∈ H then c else 0)
  rw [Fintype.sum_prod_type,set_cost univ (fun i => i ∈ H) c,
    show univ.filter (fun i => i ∈ H) = H by ext;simp] at a
  exact a

theorem reset_coin (j : Fin ℓ) (i : Fin n) :
    coin t steps (reset l steps H j k₀) i ≤ coin t steps k₀ i +
      if l.site j i ∈ H then allowance t steps n else 0 := by
  by_cases e : l.site j i ∈ H
  · have y : coin t steps (reset l steps H j k₀) i = coin t steps (blank n steps) i := by
      simp only [coin,reset,Inquiry.stock,blank,if_pos e]
    rw [y,if_pos e]
    exact (blank_coin _).trans (Nat.le_add_left ..)
  simp only [coin,Inquiry.stock,reset,if_neg e,add_zero,le_refl]

theorem reload_mass (l : Layout n ℓ N) (H : Finset (Fin N)) (b : Pages n ℓ) :
    total t steps (reload l steps H b) ≤ total t steps b + allowance t steps n * H.card := by
  rw [← allowances l H,total,total,←sum_add_distrib]
  refine sum_le_sum (fun j _ => ?_)
  rw [split_coin,split_coin,←sum_add_distrib]
  exact sum_le_sum (fun i _ => reset_coin j i)

theorem blank_mass (l : Layout n ℓ N) :
    total t steps (fun _ : Fin ℓ => blank n steps) ≤ allowance t steps n*N := by
  rw [total,←l.covers]
  have a : charge t steps (blank n steps) ≤ allowance t steps n*n := by
    rw [split_coin]
    simpa [mul_comm] using (sum_le_sum (s:=univ) (fun i _ => blank_coin (n:=n) (t:=t) (steps:=steps) i))
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,←mul_assoc,mul_comm ℓ]
  exact Nat.mul_le_mul_right _ a

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
