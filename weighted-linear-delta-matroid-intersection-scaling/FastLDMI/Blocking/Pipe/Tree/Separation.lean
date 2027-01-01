import FastLDMI.Blocking.Pipe.Tree.AtTrial

/-! The chronological schedule induces a unique owner on every full interval. -/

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

theorem Placed.aligned (a : Placed p b ll) (v : b ≤ N) : TF.Aligned (bands ll) := by
  rw [TF.Aligned,bands,List.pairwise_map]
  exact a.ordered.imp_of_mem fun _ j h => Group.before h ((a.limits _ j).2.trans v)

theorem Placed.compare (a : Placed p b ll) (m : X ∈ ll) (n : Y ∈ ll) :
    X = Y ∨ X.bound ≤ Y.base ∨ Y.bound ≤ X.base := by
  induction ll with
  | nil => cases m
  | cons Z l ih =>
    have w := (List.pairwise_cons.mp a.ordered).1
    rcases List.mem_cons.mp m with rfl|u <;> rcases List.mem_cons.mp n with rfl|v
    · exact .inl rfl
    · exact .inr (.inl (w _ v))
    · exact .inr (.inr (w _ u))
    exact ih (a.sublist (List.sublist_cons_of_sublist _ (List.Sublist.refl _))) u v

theorem Placed.same (a : Placed p b ll) (r : b ≤ N)
    (m : X ∈ ll) (n : Y ∈ ll) (d : u ∈ X.band.full) (t : u ∈ Y.band.full) : X = Y := by
  rcases a.compare m n with x|x|x
  · exact x
  · exact (lt_irrefl _ (Group.before x ((a.limits _ n).2.trans r) _ d _ t)).elim
  exact (lt_irrefl _ (Group.before x ((a.limits _ m).2.trans r) _ t _ d)).elim

theorem Placed.before (a : Placed p b ll) (r : b ≤ N)
    (m : X ∈ ll) (n : Y ∈ ll) (d : TF.Before X.band Y.band) : X.bound ≤ Y.base := by
  have v := d X.cap (mem_insert_self ..) Y.cap (mem_insert_self ..)
  rw [Fin.lt_def,Group.cap_val ((a.limits _ m).2.trans r),
    Group.cap_val ((a.limits _ n).2.trans r)] at v
  rcases a.compare m n with e|e|e
  · subst Y;omega
  · exact e
  exact (v.not_ge (Y.positive.le.trans e)).elim

end
end FastLDMI.Blocking.Tree
