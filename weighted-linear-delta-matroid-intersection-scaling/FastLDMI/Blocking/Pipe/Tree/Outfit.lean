import FastLDMI.Blocking.Pipe.Tree.Chart

/-! Local flag validity and preservation under extending the pending array. -/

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

theorem Placed.sublist (y : Placed lo hi ll) (w : rr.Sublist ll) : Placed lo hi rr :=
  ⟨y.proper,fun _ h => y.limits _ (w.subset h),y.ordered.sublist w⟩

theorem Placed.nodup (y : Placed lo hi ll) : ll.Nodup := by
  refine List.nodup_iff_pairwise_ne.mpr (y.ordered.imp ?_)
  rintro X Y h rfl
  exact X.positive.not_ge h

structure Worn (g : Fin N → Fin N) (A B : Sq K N) (k p : ℕ)
    (z : Physical N K) (X : Group N K) : Prop where
  suits : X.Suits g A k
  agree : Arms.Agree A B X.site.zone
  support : X.Support p
  stored : X.Stored z

def Stock (g : Fin N → Fin N) (A B : Sq K N) (k p : ℕ)
    (z : Physical N K) (l : List (Group N K)) :=
  ∀ X ∈ l, Worn g A B k p z X

theorem Stock.extend (s : Stock g A B k p z₀ ll) (o : Placed p b ll) (n : b ≤ N)
    (v : Extends z₀ z₁ b) : Stock g A B k p z₁ ll := by
  intro X h
  have y := s _ h
  exact { y with stored := y.stored.extend v (o.limits _ h).2 n (y.support.mono (o.limits _ h).1) y.suits }

theorem Stock.append (s : Stock g A B k p z₀ ll) (o : Stock g A B k p z₀ rr) :
    Stock g A B k p z₀ (ll++rr) :=
  fun _ m => (List.mem_append.mp m).elim (s _) (o _)

end
end FastLDMI.Blocking.Tree
