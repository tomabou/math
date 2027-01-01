import FastLDMI.Blocking.Pipe.Scalar.LaneFlush

/-! The flush and all scatter and gather operations fit the same amortized estimate. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

open Mosaic
open Physical (Stroke)
namespace Wall
variable {ℓ z : ℕ} {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {u v : Fin N} {i₀ i₁ : Fin n}
  {w : Fin N → K} {xs : List (Physical.Stroke N K)}
variable {x : Data ℓ N K}

theorem drain_time (a : Permit θ N q C) (l : Mosaic.Layout n ℓ N)
    (h : (x.pending j').length ≤ 2*n) (r : z < (x.pending j').length)
    (g : n*n ≤ L + N*q*z) :
    (drain l θ x j').cost ≤ 2000*C*L + 2000*C*(N*q)*(x.pending j').length := by
  have b : n ≤ N := by
    have t := l.end_le j'
    omega
  have y : (cut l j' x).pending.length ≤ 2*n := by rwa [cut_len]
  have t := deposit_cost (k:=z) a l.positive b y (by rwa [cut_len]) g
  rw [banked,cut_len] at t
  have v := load_time l h
  have o := stamp_time l j' (flush θ (cut l j' x)).value.base x.base
  have p := l.positive
  have u := Nat.le_mul_of_pos_left n p
  have w := Nat.le_mul_of_pos_left (n*n) a.charge
  have k := Nat.mul_le_mul_left C
    (g.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (N*q) r.le) _))
  simp only [drain,load_value,callWith,sendArgs,fields,fetch1,pass1,produce,store1,returnArgs]
  ring_nf at t v o u w k ⊢
  omega

def capital (C N q : ℕ) (x : Data ℓ N K) := 2000*C*(N*q)*mass x

theorem drain_mass (l : Mosaic.Layout n ℓ N) (θ : MM.Kernels) (x : Data ℓ N K)
    (p : Fin ℓ) : mass (drain l θ x p).value + (x.pending p).length = mass x := by
  unfold mass
  rw [←show (∑ i : Fin ℓ, if i=p then (x.pending p).length else 0) =
      (x.pending p).length by simp,←sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : i = p <;> simp [drain_length,e]

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
