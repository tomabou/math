import FastLDMI.Blocking.Pipe.Tier.Region

/-! Carry the algebraic certificate across memory representations. -/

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

theorem clean : Arms.Clean g (Patch.corrected A pkt) (zones (ll++[X]) \ occupied ll S P u v i j) := by
  obtain ⟨C,c,e,f⟩ := τ.step.valid
  exact (d₀.clean_after c e).congr τ.alt (f.sub (sdiff_subset_sdiff w.pairs Subset.rfl))

theorem keep (h : Stock g A B k p z₀ ll) :
    Stock g (Patch.corrected A pkt) B k p z₁ (idle P ll) := by
  obtain ⟨C,c,e,f⟩ := τ.step.valid
  have a := h.subset (idle_sublist P ll).subset
  exact a.transfer τ.alt (fun _ m => agree_chain (d₀.retained m c e)
    (f.sub ((d₀.unpicked m).trans (sdiff_subset_sdiff w.pairs Subset.rfl))))
    (fun _ m => τ.stored (a _ m).stored)

theorem residue (a : Disjoint S (zones (ll++[X]))) :
    (S \ P) ∪ (zones (ll++[X]) \ occupied ll S P u v i j) ⊆ V \ occupied ll S P u v i j := by
  refine union_subset ?_ (sdiff_subset_sdiff w.pairs Subset.rfl)
  rw [d₀.term,occupied_eq]
  intro t h
  obtain ⟨r,z⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨w.terms r,fun n => disjoint_left.mp a r (d₀.result.1.1
    ((mem_union.mp n).resolve_left z))⟩

theorem after (a : Disjoint S (zones (ll++[X]))) :
    Region g (Patch.corrected A pkt) (S \ P)
      (zones (ll++[X]) \ occupied ll S P u v i j) s (V \ occupied ll S P u v i j) := by
  obtain ⟨_,_,_,_,_,z,y,x⟩ := w.original
  obtain ⟨t,m⟩ := union_subset_iff.mp (residue d₀ w τ a)
  exact ⟨w.sound.available τ.step,t,m,
    ⟨_,_,_,_,_,z,sdiff_subset.trans y,sdiff_subset.trans x⟩,
    fun j h b => w.detached j h (sdiff_subset b)⟩

end Carry

end
end FastLDMI.Blocking.Tree.Tier
