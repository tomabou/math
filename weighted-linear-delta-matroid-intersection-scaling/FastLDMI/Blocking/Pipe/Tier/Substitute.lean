import FastLDMI.Blocking.Pipe.Tier.OldLabels

/-! Physical rollback followed by one equivalent uncommitted pivot may replace the current working representation. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index d → Index d} {A B : Sq K d.capacity}
    {S T P H R U : SetOf d} {s : Sheet d.capacity} {f : Forecast d.capacity K}
    {bal : Curve.Balanced d} {c₀ : Archive.Context d K} {m₀ : Archive.State d K}
    {axis : Axis (Index d)} {z₀ z₁ : Physical d.capacity K} {ll rr : List (Group d.capacity K)}
    {r₁ : Authority d.capacity K} {u v i j : Index d}

variable {y y₁ : Chest d K} {z : PacketInput d K} {D₀ : Table d.capacity K}
    {F₀ : SetOf d} {X : Group d.capacity K} {items : List (Record d.capacity K)}

variable {ans : Answer d K} {report : Result (Answer d K)} {move move₁ : Movement d K}
    {parcel : Extract d.capacity K} {m₁ : Archive.State d K} {pkt : Physical.Packet K d.capacity}
    {pay₀ : (packet y s f).Log (current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

namespace Ledger
open Front Rewind
variable {B₁ : Sq K d.capacity} {r : ℕ}

def restore (y : Chest d K) (z : Physical d.capacity K) (table : Local d K) : Chest d K :=
  {y with
    diagonal := {y.diagonal with cache := table}
    stack := {y.stack with table := z}}

theorem substitute (r : Present g B k p bal y c₀)
    (v : Current (standard bal) y.diagonal.cache h a t y.cursor A B y.terms y.stack.path)
    (u : Scope s R y.terms S y.stack.path y.cursor z₀)
    (w : z₀.Valid A pkt.index pkt.update)
    (x : Arms.Agree B (Patch.corrected A pkt) (y.terms ∪ zones y.stack.path))
    (z : Alt (Patch.corrected A pkt)) (e : z₁.coeff = y.stack.table.coeff)
    (b : Arrayed z₁ (Patch.corrected A pkt) p d.globalRank)
    (j : table = (retable (standard bal) y.diagonal.cache h (bundleOf s R S pkt) t y.cursor).value)
    (depth : Wall.height table d.localRank) :
    Present g (Patch.corrected A pkt) k p bal (restore y z₁ table) c₀ ∧
    Current (standard bal) table pkt.size a y.cursor y.cursor A (Patch.corrected A pkt)
      y.terms y.stack.path := by
  subst table
  have m := r.habitat
  have o := r.ready
  have d := copy_current m x v
  have y₀ := r.resident.before.trans m.le
  obtain ⟨p₁,p₂⟩ := positions r.resident m.physical m.le
  rw [←r.sources] at p₂
  refine ⟨⟨copy_habitat m z x e b,copy_resident m x r.resident,?_,r.sources,r.future⟩,closed u w d⟩
  refine ⟨o.active,o.colors,o.valid,o.reachable,o.recorded,depth,?_,?_⟩
  · intro j' v i r₁ y₁
    obtain ⟨a₁,X,m₁,q₁⟩ := p₂ _ v
    obtain ⟨b₁,u₁,g₁⟩ := p₁ _ (o.reachable.2.1 r₁)
    exact (close_entry u w d y₀ g₁ b₁ m₁ q₁ a₁).trans (o.kept _ v _ r₁ y₁)
  intro j' v i r₁ y₁
  have r₂ : y.cursor ≤ i.val := mem_horizon.mp (r.future ▸ r₁)
  exact (close_cold u d y₀ r₂ _).trans (o.late _ v _ r₁ y₁)


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
