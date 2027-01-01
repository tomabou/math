import FastLDMI.Blocking.Pipe.Tier.Carry

/-! The clipped physical update supplies all requests. -/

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

theorem obligation (o : Alt B) (b : Stock g A B k p z₀ ll) (m : a₀ ∈ demands P ll) :
    Obligation g A B (pivotMask S P (casesOf ll) id u v i j) p z₀ pkt a₀.group := by
  have t := b _ (demand_info m).1
  obtain ⟨f,y,_⟩ := d₀.demand _ m
  have e := d₀.selected_eq _ m
  have x := d₀.packet f
  rw [y,←e] at x
  refine ⟨⟨τ.old.rep,fun _ r => τ.old.originals _ (t.support _ r),t.agree,o,τ.valid,
    x,t.suits.flag.clean,?_⟩,t.suits.size,t.support⟩
  have h := (d₀.member (d₀.area f)).2.1
  rw [y] at h
  apply (clean d₀ w τ).restrict (sdiff_subset_sdiff h Subset.rfl)
  have r := t.suits.flag.active.whole.diff x.packet.whole
  simpa [Group.band,Restore.selected] using r

theorem queue (o : Alt B) (h : Stock g A B k p z₀ ll) (l : Placed p b ll)
    (r : b ≤ N) (y : N ≤ 2^k) (x : q ≤ N)
    (room : b + jobSize (demands P ll) ≤ N) :
    Queue g A B k p q b (pivotMask S P (casesOf ll) id u v i j) pkt z₀ z₁ (demands P ll) := by
  have z := d₀.chain
  rw [sites_bands] at z
  exact ⟨y,x,l.proper,room,l.distinct_demands r P,l.pieces z P,o,τ.array,
    fun _ m => obligation d₀ w τ o h m⟩


end Carry

end
end FastLDMI.Blocking.Tree.Tier
