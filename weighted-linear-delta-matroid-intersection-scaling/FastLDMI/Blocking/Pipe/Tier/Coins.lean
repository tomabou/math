import FastLDMI.Blocking.Pipe.Tier.Deposit

/-! Epoch credits pay for moving cursors and repeated local corrections. -/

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
namespace Epoch
variable {B₀ B₁ B₂ : Sq K d.capacity} {z₂ z₃ : Physical d.capacity K}
    {Q Q₀ Q₁ J M₀ N₀ W T₀ S₀ : SetOf d} {r : ℕ}

variable {α : Source d K} {π : Plan} {e e₁ : Label d} {Y Z : State d K}

variable {D₁ D₂ : Step d K} {w : ℕ}

theorem elapsed {a b : ℕ} (h : a ≤ b) (j t : ℕ) :
    t*(b-j) ≤ t*(a-j)+t*(b-a) := by
  rw [←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem closing_bill (a : Budget d x θ C) (j : b ≤ c)
    (l : e.load + k ≤ 7*(e.paid+n)+2*M) (u : k ≤ t) :
    immediate d C e.load k (c-e.first) + 300*(d.capacity+1) ≤
    balance d C e b + payment d C M n t (c-b) := by
  have i := coin_basic a
  have v := elapsed j e.first (coin d C*d.localRank)
  have w := Nat.mul_le_mul_left (coin d C*d.globalRank) l
  have p := Nat.mul_le_mul_left (coin d C) a.rates.shape.rank
  unfold immediate balance payment
  ring_nf at v w p ⊢
  omega

theorem opening_bill (a : Budget d x θ C) (j : b ≤ c) (u : k ≤ t) (e : Label d)
    (U : SetOf d) (M n : ℕ) :
    cheap d C k + 300*(d.capacity+1) + coin d C*d.globalRank +
      balance d C (add e U (e.paid+n) k) c ≤
    balance d C e b + payment d C M n t (c-b) := by
  have i := coin_basic a
  have v := elapsed j e.first (coin d C*d.localRank)
  have w := elapsed j e.last (coin d C*d.localRank)
  have p := Nat.mul_le_mul_left (coin d C*d.localRank) u
  simp only [cheap,balance,payment,add]
  ring_nf at v w p ⊢
  omega

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
