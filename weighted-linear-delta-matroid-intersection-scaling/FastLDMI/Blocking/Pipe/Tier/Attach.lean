import FastLDMI.Blocking.Pipe.Tier.Refreshed

/-! Disjoint sites can be processed in sequence and their survey schedules concatenated. -/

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

theorem Refreshed.preserve
    (a : Queue g A B k p q b U pkt z₀ z₁ (a₀::as₀))
    (h : SiteDone s axis θ g A B k p q b U pkt z₀ z₁ a₀.group R m ll z₂ n)
    (r : Refreshed s axis θ g A (workMatrix θ B a₀.group U pkt) k p q (b+R.card) r C U pkt z₂
      as₀ rr B₂ b₂ z₃ t) :
    Stock g (Patch.corrected A pkt) B₂ k p z₃ (ll++rr) := by
  have d := a.pieces.head.mono_left h.area
  have e := h.split.stock.external (r.stays _ d)
  have l := a.room
  have v := h.given.shrink h.status
  exact (e.extend (h.split.slots.widen a.offset le_rfl) (by omega) r.extend).append r.stock
theorem add_fragment (t : Fragments g A U pkt as₀ rr)
    (h : SiteDone s axis θ g A B k p q b U pkt z₀ z₁ a₀.group R m ll z₂ n)
    (d : a₀.key ∉ as₀.map RequestArm.key) :
    Fragments g A U pkt (a₀::as₀) (ll++rr) := by
  obtain ⟨res,parts,e,w⟩ := t
  refine ⟨Function.update res a₀.key R,Function.update parts a₀.key (sites ll),?_,?_⟩
  · rw [sites_append,e,List.map_cons,List.flatMap_cons,Function.update_self]
    congr 1
    apply List.flatMap_congr
    intro i m
    have v : i ≠ a₀.key := fun a => d (a ▸ m)
    exact (Function.update_of_ne v _ _).symm
  intro a y
  rcases List.mem_cons.mp y with rfl|x
  · rw [Function.update_self,Function.update_self]
    exact ⟨h.status,h.split.march⟩
  have q : a.key ≠ a₀.key := fun v => d (List.mem_map.mpr ⟨a,x,v⟩)
  rw [Function.update_of_ne q,Function.update_of_ne q]
  exact w a x


end Work

end
end FastLDMI.Blocking.Tree.Tier
