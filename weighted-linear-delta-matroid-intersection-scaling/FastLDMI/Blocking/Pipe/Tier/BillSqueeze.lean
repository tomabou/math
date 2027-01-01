import FastLDMI.Blocking.Pipe.Tier.Compress

/-! Budget for a replacement, including all late rows and columns. -/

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

def replacementCost (d : Curve.Sizes) (C h late : ℕ) :=
  1000000*C*d.capacity*(d.globalRank+d.localRank*(h+late))

theorem fee_replace {δ₀ w m₀₀ t₀ j₀ k₀ c' : ℕ} (u : Method d x θ C π M)
    (g₀ : δ₀ ≤ d.localRank)
    (m : e.load ≤ 7*π.limit) (o : 4*π.limit < e.load)
    (b : w ≤ 3*π.limit) (t : m₀₀ ≤ 480000*C*(d.capacity*(d.globalRank+δ₀*w)))
    (p : t₀ ≤ 1500*d.capacity*((e.load+w+1)*(j₀+1)))
    (a : k₀ ≤ 80*(e.load+1)) (v : c' ≤ 100*(d.capacity+1)) :
    300+k₀+c'+m₀₀+t₀ ≤ replacementCost d C e.load j₀ := by
  have i := u.room
  have q := u.budget.rates.shape.rank
  have c := u.budget.permit.charge
  have n := u.budget.permit.positive
  have r := u.budget.permit.root_pos
  have y := (Nat.le_mul_of_pos_left d.globalRank r).trans u.budget.permit.root.le
  have t₁ := t.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul g₀ (show w ≤ e.load by omega)) _)))
  have p₁ := p.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (show e.load+w+1 ≤ d.localRank by omega)))
  have c₁ := Nat.mul_le_mul_left C (Nat.mul_le_mul_left d.capacity q)
  have c₂ := Nat.le_mul_of_pos_left (d.capacity*d.localRank*(j₀+1)) c
  have c₃ := Nat.le_mul_of_pos_left (d.capacity*d.globalRank) c
  have c₄ := Nat.le_mul_of_pos_right d.capacity r
  unfold replacementCost
  ring_nf at t₁ p₁ c₁ c₂ c₃ c₄ ⊢
  omega


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
