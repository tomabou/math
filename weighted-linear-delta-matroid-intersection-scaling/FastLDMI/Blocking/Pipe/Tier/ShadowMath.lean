import FastLDMI.Blocking.Pipe.Tier.Shadow

/-! Upper triangularity in current addresses suffices for loading an epoch into the slab profile. -/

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

theorem active (r : i ∈ R) (d : i.val < a) (y : j ∈ R \ S) (b : j.val < a) :
    amount sheet R S a xs i j = delta xs (sheet i).row.site (sheet j).col.site := by
  simp [amount,left,right,Matrix.mul_apply,delta_eq,r,d,mem_sdiff.mp y,b]

theorem idle (w : i ∉ R ∨ a ≤ i.val) : amount sheet R S a xs i j = 0 := by
  have h : ¬(i ∈ R ∧ i.val < a) := by
    rintro ⟨m,p⟩
    exact w.elim (fun y => y m) p.not_ge
  simp [amount,left,Matrix.mul_apply,h]

theorem mute (w : j ∉ R \ S ∨ a ≤ j.val) : amount sheet R S a xs i j = 0 := by
  have h : ¬((j ∈ R ∧ j ∉ S) ∧ j.val < a) := by
    rintro ⟨m,p⟩
    exact w.elim (fun y => y (mem_sdiff.mpr m)) p.not_ge
  simp [amount,right,Matrix.mul_apply,h]

structure Exact (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h a b : ℕ)
    (sheet : Sheet N) (R S : Finset (Fin N)) (xs : List (Stroke N K)) : Prop where
  old : ∀ i ∈ R, i.val < a → ∀ j ∈ R \ S, j.val < a →
    amount sheet R S a xs i j = head l x h i j
  upper : ∀ i j, j < i → amount sheet R S a xs i j = 0
  cold : ∀ i : Fin N, b ≤ i.val → ∀ j, head l x h i j = 0
  prior : ∀ i ∈ R, i.val < b


end Shadow

end
end FastLDMI.Blocking.Tree.Tier
