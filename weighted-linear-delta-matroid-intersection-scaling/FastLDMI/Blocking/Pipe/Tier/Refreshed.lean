import FastLDMI.Blocking.Pipe.Tier.Opened

/-! Collected postconditions of the small-kernel reconstruction pass. -/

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

structure Refreshed (s : Latch (Fin N)) (axis : Axis (Fin N)) (θ : MM.Kernels) (g : Fin N → Fin N)
    (A B : Sq K N) (k p q b r C : ℕ) (U : Finset (Fin N)) (pkt : Physical.Packet K N)
    (z₁ : Physical N K) (jobs : List (RequestArm N K)) (ll : List (Group N K))
    (B₁ : Sq K N) (b₁ : ℕ) (z₂ : Physical N K) (t : ℕ) : Prop where
  run : ReplayJobs s axis g θ k U pkt jobs B b z₁ ll B₁ b₁ z₂ t
  placed : Placed b b₁ ll
  extent : b₁ = b+mass ll
  small : mass ll ≤ jobSize jobs
  payment : reserve ll + jobSize jobs ≤ jobStake jobs
  extend : Extends z₁ z₂ b
  array : Arrayed z₂ (Patch.corrected A pkt) p q
  alt : Alt B₁
  stays : ∀ T, Disjoint T (jobZones jobs) → Arms.Agree B B₁ T
  stock : Stock g (Patch.corrected A pkt) B₁ k p z₂ ll
  gone : zones ll ⊆ jobZones jobs
  phases : Fragments g A U pkt jobs ll
  time : t ≤ rate C k N r pkt.size * jobSize jobs + rebuildNil

theorem Refreshed.nil (h : Queue g A B k p q b U pkt z₀ z₁ [])
    (axis : Axis (Fin N)) (θ : MM.Kernels) (r C : ℕ) (s : Latch (Fin N)) :
    Refreshed s axis θ g A B k p q b r C U pkt z₁ [] [] B b z₁ rebuildNil :=
  ⟨.nil,.nil le_rfl,rfl,le_rfl,le_rfl,.refl ..,h.array,h.matrix,
    fun _ _ _ _ _ _ => rfl,by simp [Stock],Subset.rfl,fragments_nil,
    by simp [jobSize]⟩

theorem SiteDone.area (h : SiteDone s axis θ g A B k p q b U pkt z₀ z₁ Y R m ll z₂ n) :
    zones ll ⊆ Y.site.zone := (at_end h.split.march) ▸ (h.status.sub.trans sdiff_subset)


end Work

end
end FastLDMI.Blocking.Tree.Tier
