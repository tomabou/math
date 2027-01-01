import FastLDMI.Blocking.Pipe.Tier.Execute

/-! Expansion leaves the initial committed representation and epoch credit unchanged. -/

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

variable {gain fee count calls time check work vol : ℕ}

def entry (d : Curve.Sizes) (A : Sq K d.capacity) (S : SetOf d)
    (ll : List (Group d.capacity K)) (z : Physical d.capacity K) (p b : ℕ) : State d K :=
  ⟨entered d A S ll z p b,reset d p⟩

theorem entry_free (v : Extends (Physical.beginTable A).value z₀ p) :
    cash C (entry d A S ll z₀ p b) = 0 := by
  have h := v.depth.trans (Physical.beginTable_valid _).2.2
  simp only [cash,entry,entered,clear_value,balance_zero,Nat.add_zero]
  simp [Ledger.cost,Ledger.spent,reset,rewind_zero,potential,banked,h,Front.bottom,
    Wall.capital,Wall.mass,Wall.blank,MM.tabulate_uniform]

theorem entry_stable (env : Settings α g δ π p x θ C)
    (w : ValidStart g α.matrix k p α.single α.pairs G)
    (e : Expanded axis g α.matrix α.matrix k p d.globalRank p α.pairs
      (Physical.beginTable α.matrix).value ll z₀ t) :
    Stable α g δ π bal α.matrix ∅ (entered d α.matrix α.single ll z₀ p (p+α.pairs.card))
      (reset d p) := by
  have b := Begin.start (α:=α) g w.clean.alt
  refine Stable.noEpoch ?_ e.array.rep ?_ ?_ bal δ π
  · change Begin α g ∅ α.matrix α.single (zones ll)
    rw [←at_end e.march]
    exact b
  · exact (e.extend.depth.trans (Physical.beginTable_valid _).2.2).le.trans (Nat.zero_le _)
  · rw [entered]
    simp only [clear_value]
    exact Wall.blank_height K _ _ _

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
