import FastLDMI.Blocking.Pipe.Tier.BearingTime

/-! Compute the exact charge of a local direction, the restricted matrix update, and the subsequent one-source regrouping. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

variable {s : Latch (Fin N)}
namespace Work

open Arms.Restore

structure Room (s : Latch (Fin N)) (A : Sq K N) (U : Finset (Fin N))
    (pkt : Physical.Packet K N) (Y : Group N K) : Prop where
  sound : s.Sound A Y.site.zone
  short : (s.trim (selected U Y.site)).card ≤ pkt.size+4

def align (s : Latch (Fin N)) (axis : Axis (Fin N)) (g : Fin N → Fin N)
    (θ : MM.Kernels) (B : Sq K N) (Y : Group N K) (U : Finset (Fin N))
    (pkt : Physical.Packet K N) (R : Finset (Fin N)) (n : ℕ) :=
  let r := Archive.meet Y.site.zone U
  let u := Stretch.bearing s θ B r.value Y.site.normal
  let p := Patch.run θ B pkt Y.site.zone
  ∃ j, Regroup axis g p.value U Y.site u.value R j ∧
    n = fields 2+fields 3+callWith 2+r.cost+callWith 5+u.cost+callWith 4+p.cost+
      callWith 6+j+produce 2

theorem align_det (x : align s axis g θ B Y U pkt R m)
    (y : align s axis g θ B Y U pkt T n) : R=T ∧ m=n := by
  obtain ⟨j,r,rfl⟩ := x
  obtain ⟨i,t,rfl⟩ := y
  obtain ⟨rfl,rfl⟩ := r.same t
  exact ⟨rfl,rfl⟩

theorem opens (a : Permit θ N q C) (x : Obligation g A B U p z₀ pkt Y)
    (s : Latch (Fin N)) (axis : Axis (Fin N)) : ∃ R m, align s axis g θ B Y U pkt R m := by
  let f := (Stretch.bearing s θ B (Archive.meet Y.site.zone U).value Y.site.normal).value
  obtain ⟨_,_,e⟩ := regroup axis f (Patch.prepared a x.given).2.2
  exact ⟨_,_,_,e,rfl⟩

end Work

end
end FastLDMI.Blocking.Tree.Tier
