import FastLDMI.Blocking.Pipe.Tier.Scope

/-! Consolidating the unpaid block into one projected physical product. -/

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


variable (sc : Scope sheet R S T ll c z₀)
    (val : z₀.Valid A pkt.index pkt.update)
    (hist : Current l table h a t c A (Patch.corrected A pkt) S ll)
include sc val hist

theorem closed :
    Current l (retable l table h (bundleOf sheet R T pkt) t c).value pkt.size a c c
      A (Patch.corrected A pkt) S ll := by
  have y (i j : Fin N) :
      head l (retable l table h (bundleOf sheet R T pkt) t c).value pkt.size i j =
        delta (bundleOf sheet R T pkt) i j := by
    simpa only [bundleOf_size] using retable_head l table h (bundleOf sheet R T pkt) t c i j
  refine ⟨hist.ages.trans hist.last,le_rfl,hist.lower,?_,?_⟩
  · intro X m j d b i v e a
    rw [y]
    exact sc.balance val e a m d b
  intro i v j
  rw [y,bundleOf_value]
  exact Change.idle_row (fun m => v.not_gt (sc.low _ m))

theorem close_entry (r : c ≤ N) (e : Port S ll i u) (y : i.val < c)
    (m : X ∈ ll) (w : j ∈ X.band.via) (d : j.val < c) :
    Wall.cell l (retable l table h (bundleOf sheet R T pkt) t c).value j i =
      Wall.cell l table j i := by
  rw [retable_cell _ _ _ _ hist.last r]
  split
  · rfl
  rename_i g
  rw [sc.balance val e y m w d,←hist.read _ m _ w (by omega) _ _ e (by omega)]
  exact Front.split ..

omit val in
theorem close_cold (r : c ≤ N) (e : c ≤ i.val) (j : Fin N) :
    Wall.cell l (retable l table h (bundleOf sheet R T pkt) t c).value j i =
      Wall.cell l table j i := by
  rw [retable_cell _ _ _ _ hist.last r]
  split
  · rfl
  rw [bundleOf_value,Change.idle_row (fun m => e.not_gt (sc.low _ m)),←hist.late _ e j]
  exact Front.split ..


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
