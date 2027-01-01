import FastLDMI.Blocking.Pipe.Tier.Extend

/-! Apply the transpose of the extension map in a rectangular matrix-vector product over the compact list of deleted locks. -/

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

def adjust (s : Latch (Fin N)) (B : Sq K N) (f : Fin N → K) (y : Fin k → Fin N) :=
  let r := tabulate (Bound.given k) fun j =>
    Result.mk (s.arm (y j)) (2*fetch1+produce 1)
  let c := tabulate (Bound.given k) fun j =>
    Result.mk (f (y j)) (2*fetch1+produce 1)
  let m := Needle.response Bᵀ r.value c.value
  let p := tabulate (Bound.given N) fun i =>
    Result.mk (f i + m.value i) (2*fetch1+arith1+produce 1)
  Result.mk p.value (fields 3+2*callWith 2+r.cost+c.cost+pass1+callWith 3+m.cost+
    callWith 2+p.cost+produce 1)

theorem adjust_value (h : Chosen w y) (t : mask w = s.links Y) :
    (adjust s B f y).value = s.normal B Y f := by
  simp only [adjust,MM.tabulate_uniform,Needle.response_eq,
    Matrix.mulVec_mulVec,MM.Schur.mul_selector]
  funext i
  rw [Latch.normal]
  apply congrArg (f i + ·)
  change ∑ j, B (s.arm (y j)) i * f (y j) = _
  rw [←t]
  refine sum_bij (fun j _ => y j) (fun j _ => Needle.selected_mem h j)
    (fun _ _ _ _ e => h.injective e) ?_ (fun _ _ => mul_comm ..)
  intro j m
  obtain ⟨v,rfl⟩ := (h.range j).mp m
  exact ⟨v,mem_univ _,rfl⟩

theorem adjust_time (s : Latch (Fin N)) (B : Sq K N) (f : Fin N → K) (y : Fin k → Fin N) :
    (adjust s B f y).cost ≤ 120*(N+1)*(k+1) := by
  simp only [adjust,MM.tabulate_uniform,MM.loopCost,Needle.response_eq,
    callWith,fields,fetch1,pass1,arith1,produce,store1,sendArgs,returnArgs]
  ring_nf
  omega

end Stretch

end
end FastLDMI.Blocking.Tree.Tier
