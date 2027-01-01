import FastLDMI.Blocking.Pipe.Tree.Reject

/-! Committed prefix of a speculative run. The total reservation need not be rolled back on a success. -/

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

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

structure Committed (g : Fin N → Fin N) (A B : Sq K N) (k p q : ℕ) (S : Finset (Fin N))
    (ll : List (Group N K)) (b : ℕ) (s : Sheet N) (z : Physical N K)
    (n : ℕ) (r : Authority N K) : Prop where
  issued : r = r.tag.ticket
  details : ∃ X items,
    Meeting s S r.tag.path r.tag.date n p items r.tag.left r.tag.right g A B k q z X ∧
    Protect g A S (zones ll) (zones (r.tag.path ++ [X]))
  amount : r.tag.date + 2 + reserve r.tag.path ≤ b + reserve ll
  lower : b ≤ r.tag.date

theorem Committed.grow (a : Committed g A B k p q S (ll++rr) (b+X.size) s z₂ n r₁)
    (d : Descent g A B k p q S ll X b z₀ rr z₁) :
    Committed g A B k p q S (ll++[X]) b s z₂ n r₁ := by
  have t := d.total
  exact ⟨a.issued,by rw [← d.same];exact a.details,
    a.amount.trans (by omega),(Nat.le_add_right ..).trans a.lower⟩

theorem Committed.leaf (a : Committed g A B k p q S ll (b+2) s z₂ n r₁)
    (e : X.size = 2) (d : Protect g A S (zones (ll++[X])) (zones ll)) :
    Committed g A B k p q S (ll++[X]) b s z₂ n r₁ := by
  have t := leaf_funds ll e
  obtain ⟨Y,h,m,v⟩ := a.details
  exact ⟨a.issued,⟨Y,h,m,d.trans v⟩,a.amount.trans (by omega),(Nat.le_add_right ..).trans a.lower⟩

end
end FastLDMI.Blocking.Tree
