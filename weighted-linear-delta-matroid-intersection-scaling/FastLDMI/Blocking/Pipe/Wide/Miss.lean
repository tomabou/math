import FastLDMI.Blocking.Pipe.Wide.Won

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

namespace Panel
variable (cert : Panel axis g A ω edge.tools bal k p quota edge.area.capacity c τ y c₀ f s t report pay₀)
  (env : Epoch.Sound α g δ p)
  (st : Located α g δ k p bal A Q y c₀)
include cert env st

variable (wallet : Budget edge θ C)
include wallet

theorem missed (h : pay₀.winner = none) (v : Rejected (packet y s f) f.claims) :
    Verified edge C α g δ A Q k p quota bal y c₀ (crop y f report.value).value
      (shiftCost t (prepare y f).cost report.cost (missTime (crop y f report.value).cost)) := by
  have a := cert.stage
  have r := a.fence (a.agenda.last a.view)
  obtain ⟨m,z⟩ := cert.proof.truncated r h
  have q := a.agenda.rejected a.view a.arrival.paths v
  have b := st.memory
  have l := a.agenda.extend.depth.trans b.count
  rw [cert.empty_value]

  refine ⟨cert.failed_flow _,A,_,⟨by simpa only [union_empty] using st.history.sub q.sub,
    ⟨projected b.origin st.now cert.plan cert.room,by simpa only [union_empty] using l,cert.proof.zero⟩,
    ⟨a.agenda.finish,a.destination,m,rfl,rfl⟩⟩,q.push,?_⟩
  intro w₀ e
  change width α δ (Q ∪ ∅) ≤ w₀ at e
  rw [union_empty] at e
  have l₀ := l.le.trans ((width_full env st.history.block).trans e)
  have t₀ := cert.proof.reprice (covers wallet.royalties bal w₀) (credit wallet.royalties bal w₀) l₀
  have p := t₀.rejection_charge (domain y.terms f.finish.path)
  rw [a.length] at p
  refine ⟨_,_,p,cert.tallied z,?_⟩
  simp only [mul_zero,add_zero]
  exact cost_miss cert.covered cert.overhead (by unfold traffic;simp only;omega)
    cert.empty_cost C edge.root w₀

theorem done :
    ∃ u n, ShiftRun δ ω axis g θ edge.tools k quota bal y Q u n ∧
      Verified edge C α g δ A Q k p quota bal y c₀ u n := by
  rcases cert.proof.outcome with ⟨u,h,v⟩|⟨r,P,u,l,w,ts,us,e₀,n⟩
  · exact ⟨_,_,.run cert.plan.run cert.formed cert.search (.miss u),
      cert.missed env st wallet h v⟩
  obtain ⟨i,j,X,items,k⟩ := cert.hit u l w e₀ n
  exact Event.win k env st wallet

end Panel

end
end FastLDMI.Blocking.Tree.Tier.Wide
