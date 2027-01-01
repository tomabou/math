import FastLDMI.Blocking.Pipe.Tier.Maintain

/-! The recorded value and age invariants after a short step. -/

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

theorem adding :
    Current l (lift table (bundleOf sheet (domain (S \ P) (Tree.idle P ll)) S pkt))
      (pkt.size+h) a b c A (Patch.corrected B pkt) (S \ P) rr := by
  have d := d₀.visit.now
  let R := domain (S \ P) (Tree.idle P ll)
  have lift_eq (i j : Fin N) :
      head l (lift table (bundleOf sheet R S pkt)) (pkt.size+h) i j =
        head l table h i j + Change.difference sheet R S pkt i j := by
    simpa only [bundleOf_size,bundleOf_value] using lifted l table (bundleOf sheet R S pkt) h i j
  refine ⟨hist.ages,hist.last,maintain hist d₀ x₀ w₀ τ₀ n₀ m₀,?_,?_⟩
  · intro Y m j' v f i' u' e r
    have n := old_label n₀.placed n₀.le m₀ m v (f.trans_le hist.last)
    have y := (mem_idle.mp n).1
    have o := e.older n₀.placed n₀.le m₀ Subset.rfl (r.trans_le hist.last)
    rw [lift_eq,hist.read _ y _ v f _ _ (o.restrict sdiff_subset (idle_sublist P ll).subset) r]
    exact added d τ₀.valid (fun _ m => (d₀.stock _ m).stored) sdiff_subset
      (idle_sublist P ll).subset n v o
  intro a m j
  rw [lift_eq,hist.late _ m,zero_add]
  apply Change.idle_row
  intro e
  rcases mem_union.mp e with i|r
  · exact m.not_gt ((d.below _ (sdiff_subset i)).trans_le (d.placed.proper.trans d.future))
  obtain ⟨Y,v,h⟩ := label_iff.mp r
  have t := (mem_idle.mp v).1
  exact m.not_gt ((((Group.via (d.limit t) _).mp h).2.trans_le
    (d.placed.limits _ t).2).trans_le d.future)


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
