import FastLDMI.Blocking.Pipe.Tree.Entered

/-! Correctness and cost of the padded program, without any promise on how many ordinary pairs a solution uses. -/

namespace FastLDMI.Blocking.Tree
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
variable {goal gain count calls time check work vol : ℕ} {c₁ : Archive.Context d K}

def executionFee (d : Curve.Sizes) (x : Curve.Schedule) (C k L count : ℕ) :=
  foundation d.capacity k + L + campaignFee d x C k + costByLabel d C * count

theorem execute_spec (a : Budget d x θ C) (r : LastRule axis θ K G L)
    (w : ValidStart g A k p S R G) :
    ∃ T U gain time,
      Execute axis g θ x k p a.rates.shape A S R G (T ∪ U) time ∧
      Response g A S R G T U gain ∧
      time ≤ executionFee d x C k L (T.card+U.card) := by
  obtain ⟨ll,z,t,e⟩ := w.initialize axis
  obtain ⟨h,u⟩ := w.ready a.rates.shape e
  obtain ⟨T,U,n,m,v,q,f⟩ := h.campaign a r u
  have b := f.bound a (entry_cash e.extend) (q.ceiling.trans w.bound)
    ((Nat.le_add_right ..).trans u)
  refine ⟨T,U,n,executeTime d A ll t m,.invoke e.run ?_,?_,?_⟩
  · rw [(pushAll_eq ..).1,List.nil_append]
    exact v
  · change Response g A S (zones ll) G T U n at q
    rwa [at_end e.march]
  have y := e.start_price (n:=m) a.rates.shape
  unfold executionFee
  omega

end
end FastLDMI.Blocking.Tree
