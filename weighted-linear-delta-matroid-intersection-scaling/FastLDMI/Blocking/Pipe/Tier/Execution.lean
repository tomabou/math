import FastLDMI.Blocking.Pipe.Tier.EntryCredit

/-! Complete charged execution on the padded axes, with cost measured by paid physical labels. -/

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

theorem execute_spec (env : Settings α g δ π p x θ C)
    (r : LastRule axis θ K G L) (w : ValidStart g α.matrix k p α.single α.pairs G)
    (l : Tolerable d (lengthCharge π α.bound) G) :
    ∃ T U gain time,
      Execute δ π axis g θ x k p env.method.budget.rates.shape α.matrix α.single α.pairs
        G (T ∪ U) time ∧
      Response g α.matrix α.single α.pairs G T U gain ∧
      time ≤ 1000000*executionFee d x C k L (δ.fees (T ∪ U)).card := by
  have a := env.method.budget
  obtain ⟨ll,z,t,e⟩ := w.initialize axis
  obtain ⟨h,u⟩ := w.ready a.rates.shape e
  let y := entry d α.matrix α.single ll z p (p+α.pairs.card)
  obtain ⟨T,U,n,m,v,q,f⟩ := campaign (Y:=y) env r h (entry_stable env w e) u
  have b := f.bound a (entry_cash e.extend) (entry_free e.extend) (q.ceiling.trans w.bound)
    (l.mono q.ceiling) (by simpa using card_le_univ (T ∪ U)) ((Nat.le_add_right ..).trans u)
  refine ⟨T,U,n,initTime d α.matrix ll t m,.invoke e.run ?_,?_,?_⟩
  · rw [(pushAll_eq ..).1,List.nil_append,makeLabel_eq]
    exact v
  · change Response g α.matrix α.single (zones ll) G T U n at q
    rwa [at_end e.march]
  have x := init_price (n:=m) a.rates.shape e
  unfold executionFee
  omega

end Epoch

end
end FastLDMI.Blocking.Tree.Tier
