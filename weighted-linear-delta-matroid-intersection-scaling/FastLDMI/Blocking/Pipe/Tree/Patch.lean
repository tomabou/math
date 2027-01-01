import FastLDMI.Blocking.Pipe.Tree.NeedleLine

/-! A site larger than the update rank and a site smaller than the update rank both use the same local buffer. Deposits here are priced by the site dimension alone. -/

namespace FastLDMI.Blocking.Tree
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

namespace Patch
variable {f : Fin m → Fin N} {u₀ : Square m K} {xs : List (Physical.Stroke N K)}
  {w₀ : Flags N} {z₀ : Physical N K} {b₀ : Physical.Packet K N}

variable {ys : List (Physical.Stroke m K)}

theorem full (a : Permit θ N q C) (e : 0 < m) (d : m ≤ N)
    (h : u₀.pending.length ≤ 2*m) (t : m < u₀.pending.length) :
    (flush θ u₀).cost ≤ banked C m q u₀ := by
  have l := flush_time a e d h
  have w := Nat.mul_le_mul_left (500*C)
    (Nat.mul_le_mul (Nat.le_mul_of_pos_right m a.root_pos) t.le)
  unfold banked
  ring_nf at w l ⊢
  omega

theorem price (a : Permit θ N q C) (e : 0 < m) (d : m ≤ N)
    (p : (u₀.add ys).pending.length ≤ 2*m) :
    (buffer θ m u₀ ys).cost + banked C m q (buffer θ m u₀ ys).value ≤
      banked C m q (u₀.add ys) + 160*m := by
  have h := buffer_control e le_rfl p
  simp only [callWith,fields,sendArgs,produce,returnArgs,test1,store1,fetch1,pass1] at h
  rw [buffer_case]
  simp only [buffer,concat_value,length_value]
  by_cases z : m < (u₀.add ys).pending.length
  · rw [if_pos z]
    have b := full a e d p z
    have f : banked C m q (flush θ (u₀.add ys)).value = 0 := by
      rw [flush_value a e p];simp [banked]
    rw [f]
    simp only [Buffer.add] at b z ⊢
    rw [if_pos z]
    simp only
    scalar_charges
  rw [if_neg z]
  simp only [Buffer.add] at z ⊢
  rw [if_neg z]
  simp only
  scalar_charges

end Patch

end
end FastLDMI.Blocking.Tree
