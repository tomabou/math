import FastLDMI.Blocking.Pipe.Wide.Award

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
  {N m n k b c t h q z ℓ C G L M a : ℕ} {x : Tools} {ω : BandInput.Swift.Reader} {τ w : ℕ} {d : Curve.Sizes}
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
variable {α : Epoch.Source d K} {Q Q₁ Q₂ : SetOf d} {r : ℕ} {z₂ : Physical d.capacity K}
  {B₁ B₂ : Sq K d.capacity} {edge : Slots} {D₁ D₂ : Movement d K}
inductive Branch (δ : Latch (Index d)) (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Tools) (k : ℕ) (bal : Curve.Balanced d)
    (y : Chest d K) (Q : SetOf d) (s : Sheet d.capacity) (f : Forecast d.capacity K)
    (z : PacketInput d K) (ans : Answer d K) : Movement d K → ℕ → Prop
  | miss : ans.choice = none →
      Branch δ axis g θ x k bal y Q s f z ans (crop y f ans).value
        (missTime (crop y f ans).cost)
  | win {req P i j q t z₁ pkt rr B b z₂ m} : ans.choice = some (req,P) →
      (corners y.terms P req.token.left).value = (i,j) →
      Recover req.token.tag.path P req.token.tag.left req.token.tag.right i j q t →
      (packetize (d:=d) δ θ f.finish.table q.mask).value = (z₁,pkt) →
      Work.ReplayJobs δ axis g θ k q.mask pkt q.jobs y.scratch f.finish.date z₁ rr B b z₂ m →
      Branch δ axis g θ x k bal y Q s f z ans
        ⟨(award δ θ x bal y Q s f z ans req.token P q z₁ pkt rr B b z₂).value,q.mask,1⟩
        (winCost (corners y.terms P req.token.left).cost t
          (packetize (d:=d) δ θ f.finish.table q.mask).cost m
          (award δ θ x bal y Q s f z ans req.token P q z₁ pkt rr B b z₂).cost)

theorem Branch.same (u : Branch δ axis g θ x k bal y Q s f z ans D₁ m)
    (v : Branch δ axis g θ x k bal y Q s f z ans D₂ n) : D₁ = D₂ ∧ m = n := by
  cases u with
  | miss a =>
    cases v <;> first | exact ⟨rfl,rfl⟩ | simp_all
  | win a b c h i =>
    cases v with
    | miss => simp_all
    | win u v w p r =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (a.symm.trans u))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (b.symm.trans v)
      obtain ⟨rfl,rfl⟩ := c.same w
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (h.symm.trans p)
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := i.same r
      exact ⟨rfl,rfl⟩

inductive ShiftRun (δ : Latch (Index d)) (ω : BandInput.Swift.Reader) (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Tools) (k quota : ℕ) (bal : Curve.Balanced d)
    (y : Chest d K) (Q : SetOf d) : Movement d K → ℕ → Prop
  | run {f t s z report move n} :
    Project axis g y.scratch k quota 0 y.stack f t →
    (prepare y f).value = (s,z) →
    Period ω x bal z report →
    Branch δ axis g θ x k bal y Q s f z report.value move n →
    ShiftRun δ ω axis g θ x k quota bal y Q move (shiftCost t (prepare y f).cost report.cost n)

theorem ShiftRun.same (a₀ : BandInput.Swift.Available ω) (u : ShiftRun δ ω axis g θ x k quota bal y Q move m)
    (v : ShiftRun δ ω axis g θ x k quota bal y Q move₁ n) : move = move₁ ∧ m = n := by
  cases u with
  | run a b c h =>
    cases v with
    | run q r t j =>
      obtain ⟨rfl,rfl⟩ := a.same q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (b.symm.trans r)
      obtain rfl := c.unique a₀ t
      obtain ⟨rfl,rfl⟩ := h.same j
      exact ⟨rfl,rfl⟩

end
end FastLDMI.Blocking.Tree.Tier.Wide
