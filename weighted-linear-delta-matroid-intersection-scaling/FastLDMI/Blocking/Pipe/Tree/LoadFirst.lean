import FastLDMI.Blocking.Pipe.Tree.Supplied

/-! Computing and installing one valid engine in a fresh interval. -/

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

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

structure Founded (axis : Axis (Fin N)) (g : Fin N → Fin N) (A B : Sq K N)
    (k p q : ℕ) (z₀ : Physical N K) (X : Group N K) (t : ℕ) : Prop where
  run : BuildOne axis g B k X.site X.circuit t
  array : Arrayed (X.draw z₀).value A p q
  wear : Worn g A B k p (X.draw z₀).value X
  time : stepWork axis X z₀ t ≤ engineCost k * (N+1) * X.size

theorem found (axis : Axis (Fin N)) (y : N ≤ 2^k) (z : Alt B)
    (a : Arrayed z₀ A p q) (m : p ≤ b) (u : q ≤ N)
    (s : Below p W.zone) (r : b+W.zone.card ≤ N)
    (f : Arms.Clean g A W.zone) (i : W.Active g A) (v : Arms.Agree A B W.zone) :
    ∃ e t, Founded axis g A B k p q z₀ ⟨W,e,b⟩ t := by
  have n := f.congr z v
  obtain ⟨e,t,H⟩ := (DNS.solve axis n (i.congr v) (k:=k) (by simpa using y)).1
  let X : Group N K := ⟨W,e,b⟩
  have d := build_suits (X:=X) y n (i.congr v) H
  have j := d.1.congr f.alt v.symm
  have b₀ : X.bound ≤ N := by rw [Group.bound,j.size];exact r
  obtain ⟨arr,l,_⟩ := draw_spec a j s m b₀ u
  exact ⟨e,t,H,arr,⟨j,v,s,l⟩,engineTime axis a j s m b₀ u d.2⟩

end
end FastLDMI.Blocking.Tree
