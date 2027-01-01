import FastLDMI.Blocking.Pipe.Tree.Promote

/-! A single branch on the first accepted ticket. All work on this branch uses the same returned support. -/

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

def winTime (N : ℕ) (corners recover pivot rebuild afterCost : ℕ) :=
  fields 5+fields 2+fields 3+fields 5+readNode 2+fields 3+fields 3+fields 4+
  callWith 3+corners+fields 2+callWith 6+recover+fields 3+callWith 4+pivot+
  fields 2+callWith 11+rebuild+fields 4+callWith 16+afterCost+produce 3

def missTime (cost : ℕ) := fields 5+readNode 0+callWith 3+cost+produce 3

inductive Dispatch (axis : Axis (Index d)) (g : Index d → Index d)
    (θ : MM.Kernels) (x : Curve.Schedule) (k : ℕ) (bal : Curve.Balanced d)
    (y : Chest d K) (s : Sheet d.capacity) (f : Forecast d.capacity K) (z : PacketInput d K)
    (ans : Answer d K) : Movement d K → ℕ → Prop
  | miss : ans.choice = none →
      Dispatch axis g θ x k bal y s f z ans (crop y f ans).value (missTime (crop y f ans).cost)
  | win {req P i j e t z₁ pkt rr B b z₂ m} : ans.choice = some (req,P) →
      (corners y.terms P req.token.left).value = (i,j) →
      Recover req.token.tag.path P req.token.tag.left req.token.tag.right i j e t →
      (flip θ d.globalRank f.finish.table e.mask).value = (z₁,pkt) →
      Rebuild axis g θ k e.mask pkt e.jobs y.scratch f.finish.date z₁ rr B b z₂ m →
      Dispatch axis g θ x k bal y s f z ans
        (afterWin θ x bal y s f z ans req.token P e z₁ rr B b z₂).value
        (winTime d.capacity (corners y.terms P req.token.left).cost t
          (flip θ d.globalRank f.finish.table e.mask).cost m
          (afterWin θ x bal y s f z ans req.token P e z₁ rr B b z₂).cost)

theorem Dispatch.same (u : Dispatch axis g θ x k bal y s f z ans move m)
    (v : Dispatch axis g θ x k bal y s f z ans move₁ n) : move = move₁ ∧ m = n := by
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

end
end FastLDMI.Blocking.Tree
