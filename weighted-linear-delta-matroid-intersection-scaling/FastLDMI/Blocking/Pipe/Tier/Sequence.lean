import FastLDMI.Blocking.Pipe.Tier.SoloSpec

/-! Process consecutive chunks and concatenate their ordered directions. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}


namespace Sweep
open Matrix
variable {B : Rect K k N} {A : Rect K N k} {H D G E : Sq K k}
  {i j : Fin N} {p : Fin k} {v : Fin k → K}
  {R : MM.Schur.Report K k k}

variable {mask₀ : Flags k} {is : List (Fin k)} {xs ys : List (Spot N k K)} {x₀ : Spot N k K}

def run (θ : MM.Kernels) (B : Rect K k N) :
    ℕ → ℕ → Sq K k → Result (List (Spot N k K))
  | 0, _, _ => ⟨[],test1+formNode 0+produce 1⟩
  | n+1, m, H =>
    let p := solo θ B H m
    let t := run θ B n (m+k) p.value.1
    let z := concat p.value.2 t.value
    ⟨z.value,test1+callWith 4+p.cost+fields 2+2*arith1+
      callWith 5+t.cost+callWith 2+z.cost+produce 1⟩

theorem run_ok (a : Price θ K k q C) (e : Quotient B H m) (h : N ≤ m+n*k) :
    Exact B H m (run θ B n m H).value := by
  induction n generalizing H m with
  | zero => exact .nil e (by simpa using h)
  | succ n ih =>
    simp only [run,concat_value,solo_value a]
    have x := MM.Schur.eliminate_valid a.good (H*slice B m)
    exact .cons e x (ih (e.advance x.inv) (by rw [Nat.succ_mul] at h;omega))

theorem run_cost (a : Price θ K k q C) (B : Rect K k N) (H : Sq K k) (m n : ℕ) :
    (run θ B n m H).cost ≤ 650*C*(k*k*q)*n+10 := by
  induction n generalizing H m with
  | zero => simp only [run];scalar_charges
  | succ n ih =>
    have y := solo_price a B H m
    have w := ih (solo θ B H m).value.1 (m+k)
    have t := concat_cost (solo θ B H m).value.2 (run θ B n (m+k) (solo θ B H m).value.1).value
    have b := solo_length a B H m
    have u := a.positive
    have l := (Nat.le_mul_of_pos_right k u).trans ((Nat.le_mul_of_pos_right _ a.rate).trans
      (Nat.le_mul_of_pos_left _ a.fixed))
    simp only [run,callWith,fields,sendArgs,fetch1,pass1,store1,produce,returnArgs,test1,arith1]
    ring_nf at y w t l ⊢
    omega


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
