import FastLDMI.Blocking.Pipe.Tier.Advance

/-! Live external entries of surviving groups are correct for the clipped update. -/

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
variable {V D₁ D₂ : Finset (Fin N)} {z₄ : Physical N K}
  {sheet : Sheet N} {items : List (Record N K)}

variable (d₀ : Drawn g A S ll X u v F l₀ r₀ P i j)
  (w : Region g A S (zones (ll++[X])) s V)
  (τ : Turn A s V (occupied ll S P u v i j) p q z₀ z₁ pkt)
namespace Carry
include d₀ w τ

omit τ in
theorem residual_row {a : Fin N} (h : a ∈ domain (S \ P) (idle P ll)) :
    rowAt S id (owner ll) a ∈ V \ occupied ll S P u v i j := by
  refine mem_sdiff.mpr ⟨?_,d₀.safe h⟩
  rcases mem_union.mp h with m|m
  · rw [rowAt,if_pos (mem_sdiff.mp m).1]
    exact w.terms (mem_sdiff.mp m).1
  obtain ⟨Y,e,q⟩ := label_iff.mp m
  have b : Y.band ∈ bands ll := List.mem_map.mpr ⟨_,(mem_idle.mp e).1,rfl⟩
  rw [d₀.via_row b q]
  exact w.pairs ((d₀.member b).2.1 (d₀.member b).1.mem)

theorem external {a c : Fin N} (e : Route.Dual F S P l₀ r₀ Z)
    (l : Live F Z S (domain S ll) P a) (h : a ∈ domain (S \ P) (idle P ll))
    (m : Y ∈ idle P ll) (r : c ∈ Y.band.via) (n : a ∉ Y.band.via) :
    Z a ⬝ᵥ F c = Patch.corrected A pkt (rowAt S id (owner ll) a) ⬝ᵥ tint ll c := by
  obtain ⟨D,δ,t,π⟩ := τ.step.valid
  have b : Y.band ∈ bands ll := List.mem_map.mpr ⟨_,(mem_idle.mp m).1,rfl⟩
  have k := (d₀.unpicked m).trans (sdiff_subset_sdiff w.pairs Subset.rfl)
  rw [d₀.external e l h m r n δ t,dotProduct_comm,dotProduct_comm (Patch.corrected A pkt _)]
  exact Arms.support_dot (((d₀.ready _ b).inside _ r).1.mono k) (π _ (residual_row d₀ w h))

end Carry

end
end FastLDMI.Blocking.Tree.Tier
