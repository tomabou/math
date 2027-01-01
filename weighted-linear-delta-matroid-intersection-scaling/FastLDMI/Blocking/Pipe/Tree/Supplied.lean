import FastLDMI.Blocking.Pipe.Tree.EngineTime

/-! Terminal site data after deployment in the work matrix. -/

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

def Below (p : ℕ) (S : Finset (Fin N)) := ∀ i ∈ S, i.val < p

theorem Below.mono (y : Below p S) (q : T ⊆ S) : Below p T := fun _ v => y _ (q v)

structure Supplied (axis : Axis (Fin N)) (g : Fin N → Fin N) (A B : Sq K N)
    (k p q b : ℕ) (S : Finset (Fin N)) (D : List (Zone N K)) (z₀ : Physical N K)
    (ll : List (Group N K)) (z₁ : Physical N K) (m : ℕ) : Prop where
  load : Install axis g B k D b z₀ ll (b+S.card) z₁ m
  slots : Placed b (b+S.card) ll
  same : sites ll = D
  total : mass ll = S.card
  extend : Extends z₀ z₁ b
  array : Arrayed z₁ A p q
  stock : Stock g A B k p z₁ ll
  time : m ≤ engineCost k*(N+1)*S.card + nullWork

theorem Supplied.nil (axis : Axis (Fin N)) (b k : ℕ) (g : Fin N → Fin N) (B : Sq K N)
    (a : Arrayed z₀ A p q) : Supplied axis g A B k p q b ∅ [] z₀ [] z₀ nullWork :=
  ⟨.nil,.nil le_rfl,rfl,rfl,.refl ..,a,by simp [Stock],by simp⟩

theorem stocked_single (f : X.Suits g A k) (a : Arms.Agree A B X.site.zone)
    (r : X.Support p) (s : X.Stored z₀) : Stock g A B k p z₀ [X] := by
  intro Y h
  obtain rfl := List.mem_singleton.mp h
  exact ⟨f,a,r,s⟩

end
end FastLDMI.Blocking.Tree
