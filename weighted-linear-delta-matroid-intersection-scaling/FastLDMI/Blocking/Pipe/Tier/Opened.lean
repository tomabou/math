import FastLDMI.Blocking.Pipe.Tier.Jobs

/-! Reopen one site and transport every untouched obligation to the new numerical table. -/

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

theorem start (a : Queue g A B k p q b U pkt z₀ z₁ (a₀::as₀))
    (u : Room s A U pkt a₀.group) (axis : Axis (Fin N)) (v : Permit θ N r C) :
    ∃ R m ll z₂ n, SiteDone s axis θ g A B k p q b U pkt z₀ z₁ a₀.group R m ll z₂ n := by
  have h := a.current
  obtain ⟨R,m,f⟩ := opens v h s axis
  obtain ⟨e,r,_⟩ := Patch.prepared v h.given
  have y : Restored g A U pkt a₀.group R := surveyed v h u f
  have n : Below p a₀.group.site.zone := h.support
  have d := y.sub.trans sdiff_subset
  have l := h.shrink y
  have j := a.room
  obtain ⟨_,_,_,w⟩ := expand axis a.upper r a.array a.offset a.rank (n.mono d)
    (by omega) y.clean (e.sub d)
  exact ⟨_,_,_,_,_,h,f,w,r,y⟩

theorem SiteDone.stays (h : SiteDone s axis θ g A B k p q b U pkt z₀ z₁ Y R m ll z₂ n)
    (v : Permit θ N r C) (t : Disjoint T Y.site.zone) :
    Arms.Agree B (workMatrix θ B Y U pkt) T := Patch.stays v h.given.nonempty t B pkt

theorem advance (a : Queue g A B k p q b U pkt z₀ z₁ (a₀::as₀))
    (v : Permit θ N r C) (y : SiteDone s axis θ g A B k p q b U pkt z₀ z₁ a₀.group R m ll z₂ n) :
    Queue g A (workMatrix θ B a₀.group U pkt) k p q (b+R.card) U pkt z₀ z₂ as₀ := by
  have c := a.room
  have h := y.given.shrink y.status
  refine ⟨a.upper,a.rank,a.offset.trans (Nat.le_add_right ..),by omega,
    (List.nodup_cons.mp a.unique).2,(List.pairwise_cons.mp a.pieces).2,y.alt,y.split.array,?_⟩
  intro j t
  exact (a.ready _ (.tail _ t)).change y.alt
    (y.stays v ((List.pairwise_cons.mp a.pieces).1 _ t).symm)


end Work

end
end FastLDMI.Blocking.Tree.Tier
