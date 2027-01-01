import FastLDMI.Blocking.Pipe.Tier.CertWin

/-! A successful step has an execution witness with the certified cumulative charge. -/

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

namespace Hit
variable (cert : Tree.Hit axis g A θ x k p quota C y c₀ f s t report pay₀ r₁ P i j X items)
    (env : Settings α g δ π p x θ C)
    (st : Stable α g δ π bal A Q y e)
include cert env st


variable {dt mt : ℕ} (due : Debited d π δ C p e A Q (chosenSet y r₁ P i j)
    f.finish.table z₁ w pkt dt)
include due


theorem with_debit
    (jd : debit δ θ π x e f.finish.table (chosenSet y r₁ P i j) = Result.mk (w,z₁,pkt) dt) :
    ∃ u n, Period δ π axis g θ x k quota bal ⟨y,e⟩ u n ∧
    Verified α g δ π A Q x C k p quota bal ⟨y,e⟩ c₀ u n := by
  have h := cert.context
  have v := h.visit.now
  obtain ⟨a,r,d₀⟩ := cert.picked.recovered h.stock v.placed v.le
  have k₀ := st.region env
  obtain ⟨rr,B,b,z₂,m,r₀⟩ := Event.reconstruct cert k₀ due.turn
  have q := mural_ok cert env st due
  obtain ⟨c₁,o⟩ := Event.record cert k₀ due.turn q.read
  refine ⟨_,_,?_,verified cert env st due r₀ q rfl d₀ o⟩
  refine .run cert.panel.plan.run cert.panel.formed cert.panel.search ?_
  have j₁ := @Branch.win K _ _ d δ π axis g θ x k bal y e s f (packet y s f) report.value
    (Ticket.bid (packet y s f).raw r₁) P i j (chosenPacket y r₁ P i j)
    a w z₁ pkt rr B b z₂ m cert.response cert.indices r (congrArg MM.Result.value jd) r₀.run
  simp only [show (chosenPacket y r₁ P i j).mask = chosenSet y r₁ P i j from rfl,jd] at j₁
  exact j₁

omit due in
theorem done : ∃ u n, Period δ π axis g θ x k quota bal ⟨y,e⟩ u n ∧
    Verified α g δ π A Q x C k p quota bal ⟨y,e⟩ c₀ u n :=
  with_debit cert env st (debit_ok cert env st) rfl

end Hit
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
