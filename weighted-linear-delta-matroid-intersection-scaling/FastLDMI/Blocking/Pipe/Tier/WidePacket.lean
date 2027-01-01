import FastLDMI.Blocking.Pipe.Tier.WideRecover

/-! Construct the clipped packet for a single success, distinct from the full reconstruction packet. -/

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
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index d)} {V : SetOf d} {table table₀ : Local d K} {c₁ : Archive.Context d K}

open Ledger Rewind
open Epoch
namespace Wide
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {δ₀ : Latch (Index d)}

variable {edge : Slots} {w : ℕ}

def packetize (δ : Latch (Index d)) (θ : MM.Kernels) (z : Physical d.capacity K)
    (U : SetOf d) :=
  let c := δ.clip U
  let v := Shuttle.batch θ z c.value.1
  Result.mk v.value (callWith 2+c.cost+fields 2+callWith 3+v.cost+produce 2)

structure PacketOf (A : Sq K N) (δ : Latch (Fin N)) (Q U : Finset (Fin N))
    (p q : ℕ) (z : Physical N K) (u : Physical N K × Physical.Packet K N) : Prop where
  valid : Turn A δ (univ \ Q) U p q z u.1 u.2
  values : u.1 = z.extend u.2.update

theorem packetize_spec (v : MM.Schur.Good θ.wide)
    (a : Arrayed z₀ A p d.globalRank) (b : Alt A)
    (h : δ.Sound A (univ \ Q)) (n : (δ.trim U).Nonempty) (e : Reg A U)
    (y : U ⊆ univ \ Q) (l : Below p U)
    (m : z₀.table.pending.length = (δ.trim Q).card)
    (w : d.globalRank = d.capacity) :
    PacketOf A δ Q U p d.globalRank z₀ (packetize (d:=d) δ θ z₀ U).value := by
  have r := (h.trim_ok b y).mpr e
  have x : Disjoint Q U := disjoint_left.mpr fun _ j i => (mem_sdiff.mp (y i)).2 j
  have k : Disjoint (δ.trim Q) (δ.trim U) := x.mono δ.trim_sub δ.trim_sub
  have j : z₀.table.pending.length+(δ.trim U).card ≤ d.globalRank := by
    rw [w,m,←card_union_of_disjoint k]
    simpa using card_le_univ (δ.trim Q ∪ δ.trim U)
  have t := Shuttle.flipped (θ:=θ) v a b n r (l.mono δ.trim_sub) j
  simp only [packetize,δ.clip_value]
  exact ⟨turn h y b t,Shuttle.append θ z₀ (δ.trim U)⟩

end Wide

end
end FastLDMI.Blocking.Tree.Tier
