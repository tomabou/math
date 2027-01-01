import FastLDMI.Blocking.Pipe.Tree.SitePrice

/-! Inductive input conditions for an ordered list of requests. -/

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

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

structure Queue (g : Fin N → Fin N) (A B : Sq K N) (k p q b : ℕ)
    (U : Finset (Fin N)) (pkt : Physical.Packet K N) (z₀ z₁ : Physical N K)
    (jobs : List (RequestArm N K)) : Prop where
  upper : N ≤ 2^k
  rank : q ≤ N
  offset : p ≤ b
  reserve : b + jobSize jobs ≤ N
  unique : (jobs.map RequestArm.key).Nodup
  pieces : Separate jobs
  matrix : Alt B
  array : Arrayed z₁ (Patch.corrected A pkt) p q
  ready : ∀ j ∈ jobs, Obligation g A B U p z₀ pkt j.group

theorem Queue.current (a : Queue g A B k p q b U pkt z₀ z₁ (a₀::as₀)) :
    Obligation g A B U p z₀ pkt a₀.group := a.ready _ (.head _)

theorem Queue.room (a : Queue g A B k p q b U pkt z₀ z₁ (a₀::as₀)) :
    b+a₀.group.size+jobSize as₀ ≤ N := by
  simpa only [jobSize_cons,Nat.add_assoc] using a.reserve

structure Opened (axis : Axis (Fin N)) (θ : MM.Kernels) (g : Fin N → Fin N)
    (A B : Sq K N) (k p q b : ℕ) (U : Finset (Fin N)) (pkt : Physical.Packet K N)
    (z₀ z₁ : Physical N K) (Y : Group N K) (R : Finset (Fin N)) (m : ℕ)
    (ll : List (Group N K)) (z₂ : Physical N K) (n : ℕ) : Prop where
  given : Obligation g A B U p z₀ pkt Y
  local₀ : Patch.regrouping axis g θ B Y.site U pkt R m
  split : Expanded axis g (Patch.corrected A pkt) (workMatrix θ B Y U pkt) k p q b R z₁ ll z₂ n
  alt : Alt (workMatrix θ B Y U pkt)
  status : Restored g A U pkt Y R

end
end FastLDMI.Blocking.Tree
