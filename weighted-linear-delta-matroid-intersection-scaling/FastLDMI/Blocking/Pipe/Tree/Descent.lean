import FastLDMI.Blocking.Pipe.Tree.ProjectFixed

/-! Semantic certificate for a balanced subdivision. -/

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

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

structure Descent (g : Fin N → Fin N) (A B : Sq K N) (k p q : ℕ)
    (S : Finset (Fin N)) (ll : List (Group N K)) (X : Group N K)
    (b : ℕ) (z₀ : Physical N K) (rr : List (Group N K)) (z₁ : Physical N K) : Prop where
  start : Habitat g A B k p q z₀ S (ll++[X]) b
  unchanged : zones rr = X.site.zone
  fresh : Placed b (b+X.size) rr
  extend : Extends z₀ z₁ b
  save : reserve rr + X.size ≤ stake X.size

theorem descent (a : Habitat g A B k p q z₀ S (ll++[X]) b)
    (f : Expanded axis g A B k p q b X.site.zone z₀ rr z₁ t) (l : 2 < X.size) :
    Descent g A B k p q S ll X b z₀ rr z₁ := by
  refine ⟨a,(at_end f.march).symm,a.top.suits.size.symm ▸ f.slots,f.extend,?_⟩
  rw [a.top.suits.size] at l ⊢
  have v := split_funds f.total.le (f.balanced l)
  simpa only [Nat.add_comm,f.total] using v

theorem Descent.total (d : Descent g A B k p q S ll X b z₀ rr z₁) :
    reserve (ll++rr) + X.size ≤ reserve (ll++[X]) := by
  simp [reserve_append,reserve_cons]
  exact (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left d.save _)

theorem Descent.same (d : Descent g A B k p q S ll X b z₀ rr z₁) :
    zones (ll++rr) = zones (ll++[X]) := by simp [d.unchanged]

end
end FastLDMI.Blocking.Tree
