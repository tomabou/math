import FastLDMI.Blocking.Pipe.Tree.Interactions

/-! Membership in a left fragment is witnessed by a strict time comparison. -/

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

variable {J D' : List (Bundle N K)}

theorem Placed.lt (a : Placed p b ll) (r : b ≤ N)
    (m : X ∈ ll) (n : Y ∈ ll) (d : TF.Before X.band Y.band) : X.stamp < Y.stamp := by
  have t := X.positive.trans_le (a.before r m n d)
  exact Nat.succ_lt_succ t

theorem Placed.earlier (a : Placed p b ll) (r : b ≤ N)
    (h : bands ll = J ++ X.band :: D') (m : X ∈ ll)
    (n : Y ∈ ll) (w : Y.stamp < X.stamp) : Y.band ∈ J := by
  have t : Y.band ∈ bands ll := List.mem_map.mpr ⟨Y,n,rfl⟩
  have d := a.aligned r
  rw [h] at t d
  rcases List.mem_append.mp t with e|e
  · exact e
  rcases List.mem_cons.mp e with e|e
  · have q : Y = X := a.same r n m Y.at_cap (e ▸ Y.at_cap)
    subst Y;omega
  exact (w.not_ge (a.lt r m n (d.split.2.1.cons.1 _ e)).le).elim

theorem mem_front {H : Bundle N K} (h : bands ll = J ++ H :: D') :
    H ∈ bands ll := by rw [h];exact List.mem_append_right _ (.head _)

theorem mem_earlier {H Y : Bundle N K} (h : bands ll = J ++ H :: D') (j : Y ∈ J) :
    Y ∈ bands ll := h.symm ▸ List.mem_append_left _ j

end
end FastLDMI.Blocking.Tree
