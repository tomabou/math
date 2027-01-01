import FastLDMI.Blocking.Pipe.Tier.Jobs

/-!
# One scratch matrix per rebuild

The first coordinate of `Patch.replenish` is a specification of the
matrix already returned by `Patch.run`. The algorithm below uses
`Stretch.bearing` on this route. It never needs the separate
`Patch.direct` in the unused second coordinate of `replenish`.
-/
namespace FastLDMI.Blocking.Tree.Tier.Work.Sharing
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset Arms.Restore
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
    {N m n k b b₁ b₂ t t₁ t₂ : ℕ}
    {θ : MM.Kernels} {B F G : Sq K N} {U R : Finset (Fin N)}
    {pkt : Physical.Packet K N} {s : Latch (Fin N)} {axis : Axis (Fin N)}
    {g : Fin N → Fin N} {Y : Group N K} {xs : List (RequestArm N K)}
    {z z₁ z₂ : Physical N K} {ll rr : List (Group N K)}
open Group

def Prepare (s : Latch (Fin N)) (axis : Axis (Fin N)) (g : Fin N → Fin N)
    (θ : MM.Kernels) (B : Sq K N) (Y : Group N K) (U : Finset (Fin N))
    (pkt : Physical.Packet K N) (v : Result (Sq K N × Finset (Fin N))) :=
  let r := Archive.meet Y.site.zone U
  let u := Stretch.bearing s θ B r.value Y.site.normal
  let p := Patch.run θ B pkt Y.site.zone
  ∃ R j, Regroup axis g p.value U Y.site u.value R j ∧
    v = ⟨(p.value,R),fields 2+fields 3+callWith 2+r.cost+callWith 5+u.cost+callWith 4+p.cost+
      callWith 6+j+produce 2⟩

theorem scratch :
    workMatrix θ B Y U pkt = (Patch.run θ B pkt Y.site.zone).value := rfl

theorem prepare_iff :
    Prepare s axis g θ B Y U pkt ⟨(F,R),m⟩ ↔
      F = workMatrix θ B Y U pkt ∧ align s axis g θ B Y U pkt R m := by
  constructor
  · rintro ⟨_,j,t,h⟩
    simp only [MM.Result.mk.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    exact ⟨rfl,j,t,rfl⟩
  rintro ⟨rfl,j,t,rfl⟩
  exact ⟨R,j,t,rfl⟩

def merge (ll rr : List (Group N K)) (m n t : ℕ) : Result (List (Group N K)) :=
  let c := concat ll rr
  ⟨c.value,readNode 2+fields 2+fields 3+callWith 8+m+fields 2+callWith 7+n+
    fields 3+callWith 10+t+fields 4+callWith 2+c.cost+produce 4⟩

omit [Field K] [DecidableEq K] in
theorem merge_exact :
    merge ll rr m n t = ⟨(concat ll rr).value,refreshCost ll rr m n t⟩ := rfl

end
end FastLDMI.Blocking.Tree.Tier.Work.Sharing
