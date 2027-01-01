import FastLDMI.Blocking.Pipe.Tier.Sketch

/-! Unit-cost implementation of one square quotient update. -/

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


namespace Sweep
open Matrix
variable {B : Rect K k N} {A : Rect K N k} {H D G E : Sq K k}
  {i j : Fin N} {p : Fin k} {v : Fin k → K}
  {R : MM.Schur.Report K k k}

variable {mask₀ : Flags k} {is : List (Fin k)} {xs ys : List (Spot N k K)} {x₀ : Spot N k K}

structure Price (θ : MM.Kernels) (K : Type) [Field K] [DecidableEq K] (k q C : ℕ) : Prop where
  positive : 0 < k
  rate : 0 < q
  fixed : 0 < C
  good : MM.Schur.Good θ.wide
  product : θ.wide.work K k k k k ≤ C*(k*k*q)
  solver : ∀ D : Sq K k, (MM.Schur.eliminate θ.wide D).cost ≤ C*(k*k*q)

theorem offered (v : Permit θ N q C) (h : 0 < k) (t : k ≤ N) : Price θ K k q C :=
  ⟨h,v.root_pos,v.charge,v.square,v.wide _ h t,v.invert _ h t⟩

def read (B : Rect K k N) (m : ℕ) :=
  tabulate (Bound.given k) (fun i => tabulate (Bound.given k) (fun j =>
    Result.mk ((slice B m) i j) (arith1+test1+2*fetch1+pass1)))

def compute (θ : MM.Kernels) (H D : Sq K k) :=
  let w := θ.wide.run k H D
  Result.mk (Matrix.of w.value) (fetch1+callWith 4+w.cost+produce 1)

def lower (H E : Sq K k) :=
  tabulate (Bound.given k) (fun i => tabulate (Bound.given k) (fun j =>
    Result.mk (H i j-E i j) (4*fetch1+arith1)))

def solo (θ : MM.Kernels) (B : Rect K k N) (H : Sq K k) (m : ℕ) :=
  let c := read B m
  let e := compute θ H (Matrix.of c.value)
  let r := MM.Schur.eliminate θ.wide e.value
  let a := compute θ r.value.1 H
  let b := compute θ e.value a.value
  let w := lower H b.value
  let l := emit N m e.value a.value r.value.2.1.2 (List.finRange k)
  Result.mk (Matrix.of w.value,l.value)
    (callWith 2+c.cost+callWith 3+e.cost+fetch1+callWith 2+r.cost+
      fields 4+callWith 3+a.cost+callWith 3+b.cost+callWith 2+w.cost+
      2*k+arith1+callWith 6+l.cost+produce 2)

theorem value (x : Price θ K k q C) (H D : Sq K k) :
    compute θ H D = ⟨H*D,fetch1+callWith 4+θ.wide.work K k k k k+produce 1⟩ := by
  simp only [compute,x.good x.positive le_rfl le_rfl le_rfl H D]
  rw [MM.Seed.run_eq]


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
