import FastLDMI.Blocking.Pipe.Tree.Inspect

/-! Regroup first computes its directional response on the old square, then applies the common Schur update and calls one-source search on the residual axes. -/

namespace FastLDMI.Blocking.Tree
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

namespace Patch
variable {f : Fin m → Fin N} {u₀ : Square m K} {xs : List (Physical.Stroke N K)}
  {w₀ : Flags N} {z₀ : Physical N K} {b₀ : Physical.Packet K N}

open Arms.Restore
variable {g : Fin N → Fin N} {X : Arms.Site (Fin N) K} {p₀ : Fin N → K}
  {axis : Axis (Fin N)} {G₀ : Sq K N}

variable {n' : ℕ}

def replenish (θ : MM.Kernels) (B : Sq K N) (X : Arms.Site (Fin N) K)
    (P : Finset (Fin N)) (p : Physical.Packet K N) :=
  let f := direct θ B X P
  let m := run θ B p X.zone
  Result.mk (m.value,f.value) (callWith 4+f.cost+fetch1+callWith 4+m.cost+produce 2)

def regrouping (axis : Axis (Fin N)) (g : Fin N → Fin N) (θ : MM.Kernels)
    (B : Sq K N) (X : Arms.Site (Fin N) K) (P : Finset (Fin N)) (p : Physical.Packet K N)
    (R : Finset (Fin N)) (n : ℕ) :=
  let v := replenish θ B X P p
  ∃ k, Regroup axis g v.value.1 P X v.value.2 R k ∧
    n = callWith 5+v.cost+fields 2+callWith 6+k+produce 2

theorem regrouping_det
    (p : regrouping axis g θ B X P b₀ R n)
    (q : regrouping axis g θ B X P b₀ U n') : R = U ∧ n = n' := by
  obtain ⟨m,w,rfl⟩ := p
  obtain ⟨l,z,rfl⟩ := q
  obtain ⟨rfl,rfl⟩ := w.same z
  exact ⟨rfl,rfl⟩

structure Given (g : Fin N → Fin N) (A B : Sq K N) (X : Arms.Site (Fin N) K)
    (P : Finset (Fin N)) (z : Physical N K) (b : Physical.Packet K N) : Prop where
  rep : z.Represents A
  ident : ∀ i ∈ X.zone, pure z i
  saved : Arms.Agree A B X.zone
  alt : Alt B
  update : Physical.Valid z A b.index b.update
  used : Used g A X (selected P X)
  clean : Arms.Clean g A X.zone
  after : Arms.Clean g (corrected A b) (X.zone \ P)

end Patch

end
end FastLDMI.Blocking.Tree
