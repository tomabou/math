import FastLDMI.Blocking.Pipe.Tier.Inscribed

/-! Anything certified wholly inside a residual principal submatrix transfers to another representation. -/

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
variable {V D₁ D₂ : Finset (Fin N)} {z₄ : Physical N K}
  {sheet : Sheet N} {items : List (Record N K)}

theorem response_transfer (e : Arms.Agree A B (S ∪ R)) (x : Response g A S R ℓ T H n) :
    Response g B S R ℓ T H n := by
  refine ⟨x.terminals,x.inside,x.pairs,x.reg.congr (e.symm.sub (union_subset_union x.terminals x.inside)),
    x.count,x.ceiling,?_⟩
  intro F t D d q z p h y
  exact x.maximal _ t _ d q z p (h.congr (e.sub (union_subset_union t d))) y

theorem push_transfer (e : Arms.Agree A B (S ∪ R)) : Push g A S R B S R ∅ 0 := by
  intro ℓ Y J n r
  exact ⟨Y,J,by simp,by simp,response_transfer e.symm r⟩

theorem protect_transfer (e : Arms.Agree A B (S ∪ R)) (x : Protect g A S R H) :
    Protect g B S R H :=
  ⟨x.sub,fun _ t _ d p y => x.safe _ t _ d p (y.congr (e.sub (union_subset_union t d)))⟩

end
end FastLDMI.Blocking.Tree.Tier
