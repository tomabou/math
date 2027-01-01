import FastLDMI.Blocking.Pipe.Tier.Closing

/-! Committed-list credit, the fee meter, and compensation for late rows on the two clocks. -/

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

def coin (d : Curve.Sizes) (C : ℕ) := 1000000*C*d.capacity

def balance (d : Curve.Sizes) (C : ℕ) (e : Label d) (cursor : ℕ) :=
  32*coin d C*(d.globalRank*e.paid +
    d.localRank*(e.load+(cursor-e.first)+(cursor-e.last)))

def cash (C : ℕ) (Y : State d K) :=
  Ledger.cost C Y.epoch.load Y.node + balance d C Y.epoch Y.node.cursor

def tariff (d : Curve.Sizes) (C : ℕ) := 5000*C*(d.levels*supportCost d)

def immediate (d : Curve.Sizes) (C h k late : ℕ) :=
  2*coin d C*(d.globalRank*(h+k+1)+d.localRank*(late+1)) + tariff d C

def cheap (d : Curve.Sizes) (C k : ℕ) :=
  coin d C*(d.globalRank+d.localRank*k)

def payment (d : Curve.Sizes) (C toll fee used elapsed : ℕ) :=
  100*coin d C*(d.globalRank*(1+toll+fee)+d.localRank*(used+elapsed)) + tariff d C

@[simp] theorem balance_zero (d : Curve.Sizes) (C cursor : ℕ) :
    balance d C (reset d cursor) cursor = 0 := by simp [balance,reset]

theorem coin_basic (a : Budget d x θ C) :
    500000*(d.capacity+1) ≤ coin d C * d.globalRank := by
  have n := a.permit.positive
  have c := Nat.le_mul_of_pos_left d.capacity a.permit.charge
  have q := Nat.le_mul_of_pos_right (C*d.capacity) a.permit.root_pos
  unfold coin
  ring_nf at c q ⊢
  omega


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
