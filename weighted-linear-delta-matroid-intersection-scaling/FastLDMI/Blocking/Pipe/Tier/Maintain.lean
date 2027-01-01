import FastLDMI.Blocking.Pipe.Tier.Stay

/-! The physical difference remains upper triangular on the epoch's original labels. -/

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


variable {V : Finset (Fin N)}
    (hist : Current l table h a b c A B S ll)
    (d₀ : Meeting sheet S ll t c p items u v g B B₁ k q z₀ X)
    (x₀ : Drawn g B S ll X u v (sheetRaw sheet z₀) l₀ r₀ P i j)
    (w₀ : Region g B S (zones (ll++[X])) s V)
    (τ₀ : Turn B s V (occupied ll S P u v i j) p q z₀ z₁ pkt)
    (n₀ : Habitat g (Patch.corrected B pkt) B₂ k p q z₂ (S \ P) rr G)
    (m₀ : elders c (Tree.idle P ll) rr)
include hist d₀ x₀ w₀ τ₀ n₀ m₀

theorem maintain : Lower a A (Patch.corrected B pkt) rr := by
  intro Y m j' v Z₀ u' i' e t c'
  have f := t.trans_le (hist.ages.trans hist.last)
  have n := old_label n₀.placed n₀.le m₀ m v (lt_trans c' f)
  have q := old_label n₀.placed n₀.le m₀ u' e f
  have y := (mem_idle.mp n).1
  have z := (mem_idle.mp q).1
  have k₀ := hist.lower _ y _ v _ z _ e t c'
  have d := d₀.visit.now
  rcases before d y z v e c' with rfl|w
  · have a₀ := added (A:=A) d τ₀.valid (fun _ o => (d₀.stock _ o).stored)
      (sdiff_subset (s:=S) (t:=P)) (idle_sublist P ll).subset n v (.via q e)
    rw [←a₀,k₀,Change.internal d₀ x₀ w₀ τ₀ n v e,zero_add]
  have a₀ := d.placed.no_later d.le d₀.layout d₀.stock y v z w
  have b₀ := n₀.placed.no_later n₀.le n₀.chain n₀.stock m v u' w
  unfold cut at *
  rw [b₀,←a₀]
  rw [k₀,a₀]


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
