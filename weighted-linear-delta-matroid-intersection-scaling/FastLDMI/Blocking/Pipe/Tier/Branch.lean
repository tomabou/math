import FastLDMI.Blocking.Pipe.Tier.Route

/-! Deterministic post-search instruction with exactly one charged recovery, physical update, and reconstruction. -/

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

variable {D₁ D₂ : Step d K} {w : ℕ}

def failed (e : Label d) (v : Movement d K) : Step d K :=
  ⟨⟨v.next,e⟩,v.used,v.gain⟩

inductive Branch (δ : Latch (Index d)) (π : Plan) (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Curve.Schedule) (k : ℕ) (bal : Curve.Balanced d)
    (y : Chest d K) (e : Label d) (s : Sheet d.capacity) (f : Forecast d.capacity K)
    (z : PacketInput d K) (ans : Answer d K) : Step d K → ℕ → Prop
  | miss : ans.choice = none →
      Branch δ π axis g θ x k bal y e s f z ans (failed e (crop y f ans).value)
        (missCost (crop y f ans).cost)
  | win {req P i j q t w z₁ pkt rr B b z₂ m} : ans.choice = some (req,P) →
      (corners y.terms P req.token.left).value = (i,j) →
      Recover req.token.tag.path P req.token.tag.left req.token.tag.right i j q t →
      (debit δ θ π x e f.finish.table q.mask).value = (w,z₁,pkt) →
      Work.ReplayJobs δ axis g θ k q.mask pkt q.jobs y.scratch f.finish.date z₁ rr B b z₂ m →
      Branch δ π axis g θ x k bal y e s f z ans
        ⟨(award δ θ π x bal y e s f z ans req.token P q w z₁ pkt rr B b z₂).value,q.mask,1⟩
        (winCost (corners y.terms P req.token.left).cost t
          (debit δ θ π x e f.finish.table q.mask).cost m
          (award δ θ π x bal y e s f z ans req.token P q w z₁ pkt rr B b z₂).cost)

theorem Branch.same (u : Branch δ π axis g θ x k bal y e s f z ans D₁ m)
    (v : Branch δ π axis g θ x k bal y e s f z ans D₂ n) : D₁ = D₂ ∧ m = n := by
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
      obtain ⟨rfl,l⟩ := Prod.mk.inj (h.symm.trans p)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj l
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := i.same r
      exact ⟨rfl,rfl⟩


end Epoch

end
end FastLDMI.Blocking.Tree.Tier
