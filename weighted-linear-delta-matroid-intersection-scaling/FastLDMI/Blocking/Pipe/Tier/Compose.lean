import FastLDMI.Blocking.Pipe.Tier.Wages

/-! Inductive composition of restoration stages. -/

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

theorem Refreshed.cons (v : Permit θ N r C)
    (a : Queue g A B k p q b U pkt z₀ z₁ (a₀::as₀))
    (u₀ : Room s A U pkt a₀.group) (h : SiteDone s axis θ g A B k p q b U pkt z₀ z₁ a₀.group R m ll z₂ n)
    (next₀ : Refreshed s axis θ g A (workMatrix θ B a₀.group U pkt) k p q (b+R.card) r C U pkt z₂
      as₀ rr B₂ b₂ z₃ t) :
    Refreshed s axis θ g A B k p q b r C U pkt z₁ (a₀::as₀) (ll++rr) B₂ b₂ z₃
      (refreshCost ll rr m n t) := by
  have c := h.given.shrink h.status
  refine ⟨?_,h.split.slots.append next₀.placed,?_,?_,?_,h.split.extend.trans next₀.extend
    (Nat.le_add_right ..),next₀.array,next₀.alt,?_,next₀.preserve a h,?_,
    add_fragment next₀.phases h (List.nodup_cons.mp a.unique).1,?_⟩
  · rw [← concat_value ll rr]
    exact .cons h.local₀ h.split.run next₀.run
  · rw [next₀.extent,mass_app,h.split.total,Nat.add_assoc]
  · rw [mass_app,h.split.total,jobSize_cons]
    exact Nat.add_le_add (by omega) next₀.small
  · rw [reserve_append,jobSize_cons,jobStake_cons]
    have w := Restored.credits h.given h.status h.split
    have q := next₀.payment
    omega
  · intro T x
    rw [jobZones_cons,disjoint_union_right] at x
    exact agree_trans (h.stays v x.1) (next₀.stays _ x.2)
  · rw [zones_append,jobZones_cons]
    exact union_subset_union h.area next₀.gone
  rw [jobSize_cons,mul_add,add_assoc]
  exact (wages v u₀ h rr t).trans (Nat.add_le_add_left next₀.time _)

end Work

end
end FastLDMI.Blocking.Tree.Tier
