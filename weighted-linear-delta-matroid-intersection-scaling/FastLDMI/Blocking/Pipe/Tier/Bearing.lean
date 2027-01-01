import FastLDMI.Blocking.Pipe.Tier.ThinFire

/-! Executable local restoration source with the directional solve restricted to the compressed square. -/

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

variable {s : Latch (Fin N)} {W X Y Q : Finset (Fin N)}
  {D E : Sq K N} {x₀ x₁ x₂ : Physical N K}

open MM.Schur (selector Chosen)
open Arms.Restore
namespace Stretch
variable {f : Fin N → K} {v₀ : Fin k → K} {y : Fin k → Fin N} {w : Flags N}
  {τ : MM.Seed} {g : Fin N → Fin N} {G₀ : Site (Fin N) K}

def bearing (s : Latch (Fin N)) (θ : MM.Kernels) (B : Sq K N)
    (Y : Finset (Fin N)) (f : Fin N → K) :=
  let n := normals s B Y f
  let z := Latch.clip s Y
  let p := flags z.value.1
  let r := compact p.value
  let t := Needle.fire θ.wide B n.value r.value.index
  Result.mk t.value (callWith 4+n.cost+callWith 2+z.cost+fetch1+
    callWith 1+p.cost+callWith 1+r.cost+fields 3+callWith 4+t.cost+produce 1)

theorem bearing_good (a : Permit θ N q C)
    (v : Used g A G₀ Y) (m : Arms.Agree A B G₀.zone) (c : Arms.Clean g A G₀.zone)
    (d : s.Sound A G₀.zone) (l : S ⊆ G₀.zone \ Y) :
    SameLine S (bearing s θ B Y G₀.normal).value (Arms.Restore.wire A G₀ Y) := by
  simp only [bearing,normals_value,Latch.clip_value]
  exact fire_line a (MM.Schur.compact_chosen _) (by rw [flags_value,Latch.clip_value]) v m c d l

theorem fire_time (a : Permit θ N q C) (b : 0 < k) (l : k ≤ N)
    (B : Sq K N) (f : Fin N → K) (y : Fin k → Fin N) :
    (Needle.fire θ.wide B f y).cost ≤ 200*(N+1)*(k+1) + 600*C*(k*k*q) := by
  have w := Needle.vector_bound a b l (Needle.test B y f)
  have r := Nat.mul_le_mul_right k l
  simp only [Needle.fire,Needle.load_eq,Needle.response_eq,callWith,fields,fetch1,
    sendArgs,pass1,produce,returnArgs,store1]
  ring_nf at w r ⊢
  omega

end Stretch

end
end FastLDMI.Blocking.Tree.Tier
