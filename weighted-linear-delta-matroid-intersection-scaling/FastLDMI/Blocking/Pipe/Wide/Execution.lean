import FastLDMI.Blocking.Pipe.Wide.Execute

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h q z ℓ C G L M a : ℕ} {ω : BandInput.Swift.Reader} {τ w : ℕ} {edge : Slots}
  {θ : MM.Kernels}
open Group Archive
variable {p quota : ℕ} {g : Index edge.area → Index edge.area} {A B : Sq K edge.area.capacity}
    {S T P H R U : SetOf edge.area} {s : Sheet edge.area.capacity} {f : Forecast edge.area.capacity K}
    {bal : Curve.Balanced edge.area} {c₀ : Archive.Context edge.area K} {m₀ : Archive.State edge.area K}
    {axis : Axis (Index edge.area)} {z₀ z₁ : Physical edge.area.capacity K} {ll rr : List (Group edge.area.capacity K)}
    {r₁ : Authority edge.area.capacity K} {u v i j : Index edge.area}

variable {y y₁ : Chest edge.area K} {z : PacketInput edge.area K} {D₀ : Table edge.area.capacity K}
    {F₀ : SetOf edge.area} {X : Group edge.area.capacity K} {items : List (Record edge.area.capacity K)}

variable {ans : Answer edge.area K} {report : Result (Answer edge.area K)} {move move₁ : Movement edge.area K}
    {parcel : Extract edge.area.capacity K} {m₁ : Archive.State edge.area K} {pkt : Physical.Packet K edge.area.capacity}
    {pay₀ : (packet y s f).Log (Archive.current (packet y s f))}

open Mosaic
variable {δ : Latch (Index edge.area)} {V : SetOf edge.area} {table table₀ : Local edge.area K} {c₁ : Archive.Context edge.area K}
variable {α : Epoch.Source edge.area K} {Q Q₁ Q₂ : SetOf edge.area} {r : ℕ} {z₂ : Physical edge.area.capacity K}
  {B₁ B₂ : Sq K edge.area.capacity} {D₁ D₂ : Movement edge.area K}
variable {gain fee count calls time check work vol : ℕ}

def executionFee (edge : Slots) (C k L w : ℕ) :=
  2*foundation edge.area.capacity k + L + campaignFee edge C k w

theorem execute_spec (sw : BandInput.Swift.Available ω)
    (env : Epoch.Sound α g δ p) (wallet : Budget edge θ C)
    (bal : Curve.Balanced edge.area)
    (r : LastRule axis θ K G L) (w : ValidStart g α.matrix k p α.single α.pairs G) :
    ∃ T U gain time,
      Execute δ ω axis g θ edge.tools k p bal α.matrix α.single α.pairs G (T ∪ U) time ∧
      Response g α.matrix α.single α.pairs G T U gain ∧
      time ≤ executionFee edge C k L (width α δ (T ∪ U)) := by
  obtain ⟨ll,z,t,e⟩ := w.initialize axis
  obtain ⟨h,u⟩ := w.ready bal e
  let y := entered edge.area α.matrix α.single ll z p (p+α.pairs.card)
  obtain ⟨T,U,n,m,v,q,f⟩ := campaign sw env wallet r (located_start δ bal w e) u
  have b : EmptyCredit C y (initialContext α.single K p) := entry_cash e.extend
  have p₀ := (f (width α δ (T ∪ U)) (by rw [empty_union])).bound wallet.royalties bal
    b.blank b.old (q.ceiling.trans w.bound) ((Nat.le_add_right ..).trans u)
  refine ⟨T,U,n,initTime edge.area α.matrix ll t m,.invoke e.run ?_,?_,?_⟩
  · rw [(pushAll_eq ..).1,List.nil_append,writeSet_value,List.toFinset_nil]
    exact v
  · change Response g α.matrix α.single (zones ll) G T U n at q
    rwa [at_end e.march]
  have x := init_price (n:=m) bal e
  unfold executionFee
  omega

end
end FastLDMI.Blocking.Tree.Tier.Wide
