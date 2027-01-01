import FastLDMI.Blocking.Pipe.Tier.Debit

/-! All projected cells required by activation and the deferred or settled price. -/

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

open Ledger Rewind
namespace Epoch
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {π : Plan} {e e₁ : Label d} {Y Z : State d K}

variable {D₁ D₂ : Step d K} {w : ℕ}

def paintCost (d : Curve.Sizes) (C h k late : ℕ) :=
  4000*C*(d.levels*supportCost d) + 9500*C*(d.capacity*d.globalRank*h) +
  9500*C*(d.capacity*d.globalRank*k) + 1500*d.capacity*((h+1)*(late+1)) + 200

structure Listed (π : Plan) (C : ℕ) (bal : Curve.Balanced d) (e : Label d) (w c : ℕ)
    (table₀ table : Local d K) (s : Sheet d.capacity) (R S : SetOf d)
    (pkt : Physical.Packet K d.capacity) (time : ℕ) : Prop where
  read : Event.Readable bal s R S c pkt table₀ table
  pay : π.limit ≤ w → Wall.height table (d.localRank/2) ∧
    time + Wall.capital (2*C) d.capacity d.globalRank table ≤
    Wall.capital (2*C) d.capacity d.globalRank (Front.bottom table₀ e.load) +
      paintCost d C e.load pkt.size (c-e.first)
  defer : w < π.limit → table = Front.lift table₀ (Front.bundleOf s R S pkt) ∧
    time ≤ 1500*d.capacity*(pkt.size+1)+200

theorem mural_pay (a : Method d x θ C π M)
    (d₀ : Wall.height table₀ d.localRank)
    (v : Shadow.Exact (standard bal) table₀ e.load e.first c s T S (Shadow.top e.load z₀))
    (e₀ : e.first ≤ c) (f : c ≤ d.capacity)
    (p : e.load ≤ z₀.table.pending.length) (u : e.load ≤ d.capacity)
    (m : R ⊆ T) (b : 0 < pkt.size) (n : pkt.size ≤ d.capacity)
    (g : π.limit ≤ w) :
    let r := mural θ π bal e w c z₀ table₀ s T R S pkt
    Listed π C bal e w c table₀ r.value s R S pkt r.cost := by
  have q := a.budget.permit
  have j : Wall.height table₀ d.side := fun i => (d₀ i).trans a.budget.allowance.localHeight
  have k := (Nat.div_le_self d.localRank 2).trans a.budget.allowance.localHeight
  obtain ⟨x,t⟩ := Shadow.cleared q v e₀ f p u j k
  have o := Shadow.clear_cost q (standard bal) table₀ e₀ f p u j a.wall s T S
  obtain ⟨y,v₁⟩ := Change.post_ok (z:=d.localRank/2) q b n x (Nat.le_add_right ..)
    (standard bal) s R S
  have o₁ := Cash.post_time q b n x a.wall (standard bal) s R S
  simp only [mural,if_pos g]
  refine ⟨⟨fun i => (y i).trans (Nat.div_le_self ..),?_⟩,fun _ => ⟨y,?_⟩,
    fun e => False.elim (e.not_ge g)⟩
  · intro i h j n p w
    rw [v₁ _ _ p w,t i (sdiff_subset_sdiff m Subset.rfl h) j (n.imp_left (fun t => m t)) p]
  unfold paintCost
  rw [show 4000*C*(d.levels*supportCost d) = 2*(2000*C*(d.levels*supportCost d)) by ring]
  scalar_charges


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
