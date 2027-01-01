import FastLDMI.Blocking.Pipe.Tier.Delivery

/-! Read the epoch correction directly from unflushed physical factors. -/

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



namespace Shadow
open Mosaic Wall
open Physical (Stroke)
variable {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {p : ℕ} {x : Wall.Data ℓ N K}
    {f : Fin k → Fin N} {sheet : Sheet N} {pkt : Physical.Packet K N}

variable {u₀ : Physical N K} {i₀ i₁ : Fin N}
    {tail : Wall.Data ℓ N K} {xs ys zs : List (Physical.Stroke N K)}
    {ix : List (Fin N)}

open Front Rewind
variable {i j : Fin N} {v₀ : Fin N → K}

def top (h : ℕ) (u : Physical N K) := u.table.pending.take h

theorem top_size (e : h ≤ u₀.table.pending.length) : (top h u₀).length = h := by
  rw [top,List.length_take,min_eq_left e]

theorem balance (h : ℕ) (u : Physical N K) (i j : Fin N) :
    delta (top h u) i j =
      u.table.value i j - (rewind h u).table.value i j := by
  have z := congrArg (fun t => delta t i j) (List.take_append_drop h u.table.pending)
  simp only [delta,List.map_append,List.sum_append] at z
  simp only [top,Buffer.value,rewind,delta,←z]
  abel

theorem summary (e : u₀.Represents A) (p : (rewind h u₀).Represents B)
    (r : u₀.Holds j v₀) (i : Fin N) :
    delta (top h u₀) i j = A i ⬝ᵥ v₀ - B i ⬝ᵥ v₀ := by
  rw [balance]
  have x := congrArg (fun M : Sq K N => M i j) e
  have y := congrArg (fun M : Sq K N => M i j) p
  have c : (fun t => u₀.coeff t j) = v₀ := funext r
  simp only [Matrix.of_apply,Matrix.mul_apply] at x y
  rw [x,y,←c]
  rfl

def left (sheet : Sheet N) (R : Finset (Fin N)) (a : ℕ)
    (xs : List (Stroke N K)) : Rect K N xs.length :=
  Matrix.of fun i k =>
    if i ∈ R ∧ i.val < a then (xs.get k).1 (sheet i).row.site else 0

def right (sheet : Sheet N) (R S : Finset (Fin N)) (a : ℕ)
    (xs : List (Stroke N K)) : Rect K xs.length N :=
  Matrix.of fun k j =>
    if (j ∈ R ∧ j ∉ S) ∧ j.val < a then (xs.get k).2 (sheet j).col.site else 0

def amount (sheet : Sheet N) (R S : Finset (Fin N)) (a : ℕ)
    (xs : List (Stroke N K)) := left sheet R a xs * right sheet R S a xs


end Shadow

end
end FastLDMI.Blocking.Tree.Tier
