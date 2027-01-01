import FastLDMI.Blocking.Pipe.Tier.CloseRank

/-! Recovering current and old row positions from the resident prefix. -/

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
variable {quota acc : ℕ} {f : Forecast N K} {y : Stack N K} {r₁ : Authority N K}
variable {l : Mosaic.Layout n ℓ N} {table table₀ : Wall.Data ℓ N K}
    {sheet : Sheet N} {items : List (Record N K)}
namespace Ledger
open Front Rewind


theorem positions (r : Residency A S ll p c b F T) (x : Below p S) (w : b ≤ N) :
    (∀ i ∈ T, i.val < c ∧ ∃ u, Port S ll i u) ∧
    (∀ j ∈ T \ S, j.val < c ∧ ∃ X ∈ ll, j ∈ X.band.via) := by
  obtain ⟨old,new,rfl,v,t,rfl,_⟩ := r.split
  have k (j : Fin N) (y : j ∈ labelsOf old) :
      j.val < c ∧ ∃ X ∈ old++new, j ∈ X.band.via := by
    obtain ⟨Y,m,n⟩ := label_iff.mp y
    have a := (v.limits _ m).2
    exact ⟨((Group.via (a.trans (t.proper.trans w)) _).mp n).2.trans_le a,
      Y,List.mem_append_left _ m,n⟩
  refine ⟨?_,fun j m => k j ((mem_union.mp (mem_sdiff.mp m).1).resolve_left (mem_sdiff.mp m).2)⟩
  intro i m
  rcases mem_union.mp m with a|a
  · exact ⟨(x _ a).trans_le v.proper,_,.source a⟩
  obtain ⟨d,Y,u,h⟩ := k _ a
  exact ⟨d,_,.via u h⟩


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
