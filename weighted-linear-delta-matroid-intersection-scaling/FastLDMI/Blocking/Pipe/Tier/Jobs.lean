import FastLDMI.Blocking.Pipe.Tier.AlignFee

/-! Deterministic rebuild, retaining old indices of survivors and appending restored subgroups. -/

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

variable {s : Latch (Fin N)}
namespace Work

def refreshCost (ll rr : List (Group N K)) (m n t : ℕ) :=
  readNode 2+fields 2+fields 3+callWith 8+m+fields 2+callWith 7+n+
  fields 3+callWith 10+t+fields 4+callWith 2+(concat ll rr).cost+produce 4


inductive ReplayJobs (s : Latch (Fin N)) (axis : Axis (Fin N)) (g : Fin N → Fin N) (θ : MM.Kernels)
    (k : ℕ) (U : Finset (Fin N)) (pkt : Physical.Packet K N) :
    List (RequestArm N K) → Sq K N → ℕ → Physical N K →
      List (Group N K) → Sq K N → ℕ → Physical N K → ℕ → Prop
  | nil {B b z} : ReplayJobs s axis g θ k U pkt [] B b z [] B b z rebuildNil
  | cons {a : RequestArm N K} {as₀ B b z R m ll b₁ z₁ n rr B₂ b₂ z₂ t} :
      align s axis g θ B a.group U pkt R m →
      Expand axis g (workMatrix θ B a.group U pkt) k R b z ll b₁ z₁ n →
      ReplayJobs s axis g θ k U pkt as₀ (workMatrix θ B a.group U pkt) b₁ z₁ rr B₂ b₂ z₂ t →
      ReplayJobs s axis g θ k U pkt (a::as₀) B b z (concat ll rr).value B₂ b₂ z₂
        (refreshCost ll rr m n t)

theorem ReplayJobs.same (h : ReplayJobs s axis g θ k U pkt as₀ B b z₁ ll B₁ b₁ z₂ t₁)
    (y : ReplayJobs s axis g θ k U pkt as₀ B b z₁ rr B₂ b₂ z₃ t₂) :
    ll = rr ∧ B₁ = B₂ ∧ b₁ = b₂ ∧ z₂ = z₃ ∧ t₁ = t₂ := by
  induction h generalizing rr B₂ b₂ z₃ t₂ with
  | nil => cases y;exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons r x _ ih =>
    cases y with
    | cons s z m =>
      obtain ⟨rfl,rfl⟩ := align_det r s
      obtain ⟨rfl,rfl,rfl,rfl⟩ := x.same z
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ih m
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩

structure SiteDone (s : Latch (Fin N)) (axis : Axis (Fin N)) (θ : MM.Kernels) (g : Fin N → Fin N)
    (A B : Sq K N) (k p q b : ℕ) (U : Finset (Fin N)) (pkt : Physical.Packet K N)
    (z₀ z₁ : Physical N K) (Y : Group N K) (R : Finset (Fin N)) (m : ℕ)
    (ll : List (Group N K)) (z₂ : Physical N K) (n : ℕ) : Prop where
  given : Obligation g A B U p z₀ pkt Y
  local₀ : align s axis g θ B Y U pkt R m
  split : Expanded axis g (Patch.corrected A pkt) (workMatrix θ B Y U pkt) k p q b R z₁ ll z₂ n
  alt : Alt (workMatrix θ B Y U pkt)
  status : Restored g A U pkt Y R


end Work

end
end FastLDMI.Blocking.Tree.Tier
