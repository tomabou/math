import FastLDMI.Blocking.Pipe.Tier.Readable

/-! A separately accounted private head on each of the two kinds of pending lists. -/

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

structure Hold (bal : Curve.Balanced d) (h a t c : ℕ) (A B : Sq K d.capacity)
    (S : SetOf d) (ll : List (Group d.capacity K))
    (z : Physical d.capacity K) (table : Local d K) : Prop where
  origin : (rewind h z).Represents A
  filled : h ≤ z.table.pending.length
  space : (rewind h z).table.pending.length ≤ d.globalRank / 2
  lanes : Wall.height (bottom table h) (d.localRank / 2)
  now : Current (standard bal) table h a t c A B S ll

def spent (d : Curve.Sizes) (C h : ℕ) (z : Physical d.capacity K) (table : Local d K) :=
  2*potential C d.globalRank (rewind h z) +
    Wall.capital (2*C) d.capacity d.globalRank (bottom table h)

def cost (C h : ℕ) (y : Chest d K) :=
  spent d C h y.stack.table y.diagonal.cache

theorem start (bal : Curve.Balanced d) (c : ℕ) (S : SetOf d) (ll : List (Group d.capacity K))
    (x : z₀.Represents A) (y : z₀.table.pending.length ≤ d.globalRank/2)
    (v : Wall.height table (d.localRank/2)) :
    Hold bal 0 c c c A A S ll z₀ table := by
  refine ⟨by rwa [rewind_zero],Nat.zero_le _,by rwa [rewind_zero],?_,Current.start ..⟩
  simpa [bottom] using v

theorem money {z w : Physical d.capacity K} (e : z.table.pending.length = w.table.pending.length)
    (v : ∀ p, (table.pending p).length = (table₀.pending p).length) :
    spent d C h z table = spent d C h w table₀ := by
  simp [spent,potential,banked,rewind,e,Wall.capital,Front.same_mass h v]


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
