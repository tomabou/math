import FastLDMI.Blocking.Pipe.Tier.Exposure

/-! Factoring an update through surviving port coordinates. -/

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


theorem Port.restrict (d : Port T rr i u) (w : T ⊆ S) (m : rr ⊆ ll) : Port S ll i u := by
  cases d with
  | source a => exact .source (w a)
  | via e y => exact .via (m e) y

theorem via_mem (d : Scene sheet S ll t c items p)
    (u : T ⊆ S) (m : rr ⊆ ll) (h : X ∈ rr) (y : j ∈ X.band.via) :
    j ∈ domain T rr \ S :=
  mem_sdiff.mpr ⟨(Port.via (S:=T) h y).mem,d.low (m h) (TF.Band.mem y)⟩

theorem held (d : Scene sheet S ll t c items p) (m : X ∈ ll)
    (y : j ∈ X.band.via) (z : X.Stored z₀) :
    z₀.Holds (sheet j).col.site (X.vector j) := by
  rw [d.column m (TF.Band.mem y)]
  exact z _ (TF.Band.mem y)

theorem added (d : Scene sheet S ll t c items p) (v : z₀.Valid B pkt.index pkt.update)
    (z : ∀ X ∈ ll, X.Stored z₀) (w : T ⊆ S) (m : rr ⊆ ll) (e : X ∈ rr)
    (y : j ∈ X.band.via) (i₀ : Port T rr i u) :
    cut A B u X j + Change.difference sheet (domain T rr) S pkt i j =
      cut A (Patch.corrected B pkt) u X j := by
  have a := Change.selected v i₀.mem (via_mem d w m e y) (held d (m e) y (z _ (m e)))
  rw [(i₀.restrict w m).locate d] at a
  unfold cut
  rw [← a];abel

theorem before (d : Scene sheet S ll t c items p)
    (m : X ∈ ll) (n : Y ∈ ll) (v : j ∈ X.band.via) (e : i ∈ Y.band.via)
    (r : j < i) : X = Y ∨ X.stamp < Y.stamp := by
  have x := X.positive
  have y := ((Group.via (d.limit m) _).mp v).1
  have z := ((Group.via (d.limit n) _).mp e).2
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp m
  obtain ⟨b,rfl⟩ := List.mem_iff_get.mp n
  rcases lt_trichotomy a b with f|f|f
  · exact .inr (Nat.succ_lt_succ (x.trans_le (d.placed.ordered.rel_get_of_lt f)))
  · exact .inl (congrArg ll.get f)
  have h := d.placed.ordered.rel_get_of_lt f
  unfold stamp at y
  omega


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
