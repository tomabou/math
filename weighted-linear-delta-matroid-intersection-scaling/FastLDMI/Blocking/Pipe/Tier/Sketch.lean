import FastLDMI.Blocking.Pipe.Tier.EmitValue

/-! Assemble the global column order from consecutive square eliminations. -/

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

theorem Exact.cons (e : Quotient B H m) (r : MM.Schur.ValidReport (H*slice B m) R)
    (u : Exact B (peel H (H*slice B m) R.1) (m+k) xs) :
    Exact B H m (chosen B H m R ++ xs) := by
  have y := List.nodup_finRange k
  have l (x : Spot N k K) (h : x ∈ chosen B H m R) :
      m ≤ x.pos.val ∧ x.pos.val < m+k ∧ Safe B x := by
    obtain ⟨p,_,w,_,rfl⟩ := emitted h
    exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left p.isLt m,good e r.inv w⟩
  constructor
  · rw [List.length_append]
    exact (Nat.add_le_add (Sweep.short r y) u.short).trans (drop r.inv)
  · rw [List.map_append,List.nodup_append']
    refine ⟨distinct y,u.unique,?_⟩
    intro i t v
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp t
    obtain ⟨j,m,p⟩ := List.mem_map.mp v
    have b := u.later _ m
    rw [p] at b
    exact (l _ h).2.1.not_ge b
  · intro x h
    exact (List.mem_append.mp h).elim (fun t => (l _ t).1)
      (fun t => (Nat.le_add_right m k).trans (u.later _ t))
  · intro x h
    exact (List.mem_append.mp h).elim (fun t => (l _ t).2.2) (u.safe _)
  intro v j
  rw [expansion,List.map_append,List.sum_append]
  exact (congrArg (_+·) (u.evaluate v j)).trans (account r v _)

theorem Exact.nil (e : Quotient B H m) (u : N ≤ m) : Exact B H m [] := by
  refine ⟨Nat.zero_le _,.nil,by simp,by simp,?_⟩
  intro v j
  rw [e.vanish _ (j.isLt.trans_le u),dotProduct_zero]
  rfl


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
