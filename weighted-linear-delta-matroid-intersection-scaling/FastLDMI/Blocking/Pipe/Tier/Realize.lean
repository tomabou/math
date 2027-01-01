import FastLDMI.Blocking.Pipe.Tier.ShadowMath

/-! Eliminating the old product in the two regions, including inactive future rows. -/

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

theorem Exact.realize (u : Exact l x h a b sheet R S xs) (v : a ≤ b) (w : b ≤ N)
    (hi : i ∈ R ∨ b ≤ i.val) (hj : j ∈ R \ S) :
    Wall.cell l (retable l x h [] a b).value j i + amount sheet R S a xs i j =
      Wall.cell l x j i := by
  rw [retable_cell l _ _ _ v w]
  split
  · next z =>
      rw [add_eq_left]
      rcases z with z|z
      · exact idle (.inr z.1)
      exact mute (.inr z.1)
  · next z =>
      have d : j.val < b := u.prior _ (mem_sdiff.mp hj).1
      have t : j.val < a := by omega
      rw [show delta ([] : List (Stroke N K)) i j = 0 by rfl,add_zero,
        ←Front.split l x h i j]
      congr 1
      rcases hi with r|r
      · have m := u.prior _ r
        exact u.old _ r (by omega) _ hj t
      rw [u.cold i r, idle (.inr (v.trans r))]

theorem bottom_size (z : Wall.height (bottom x h) p) (l : Mosaic.Layout n ℓ N)
    (a b : ℕ) : Wall.height (retable l x h [] a b).value p := by
  intro j
  rw [retable_size,List.length_nil,zero_add]
  simpa only [bottom,List.length_drop] using z j

theorem bottom_cap (l : Mosaic.Layout n ℓ N) (a b C q : ℕ) :
    Wall.capital C N q (retable l x h [] a b).value =
      Wall.capital C N q (bottom x h) := by
  simpa [bottom] using retable_cap l x h [] a b C q


end Shadow

end
end FastLDMI.Blocking.Tree.Tier
