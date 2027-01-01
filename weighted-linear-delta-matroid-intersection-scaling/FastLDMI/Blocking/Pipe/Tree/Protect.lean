import FastLDMI.Blocking.Pipe.Tree.Linked

/-! Discarded pairs lie outside every feasible completion. -/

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

structure Protect (g : Fin N → Fin N) (A : Sq K N)
    (S R T : Finset (Fin N)) : Prop where
  sub : T ⊆ R
  safe : ∀ F ⊆ S, ∀ D ⊆ R, Whole g D → Reg A (F ∪ D) → D ⊆ T

theorem Protect.refl (g : Fin N → Fin N) (A : Sq K N) (S R : Finset (Fin N)) :
    Protect g A S R R := ⟨Subset.rfl,fun _ _ _ m _ _ => m⟩

theorem Protect.trans (e : Protect g A S R T) (y : Protect g A S T H) :
    Protect g A S R H :=
  ⟨y.sub.trans e.sub,fun _ h _ m w r => y.safe _ h _ (e.safe _ h _ m w r) w r⟩

variable {J : Finset (Fin N)}

def Tracked (s : Sheet N) (S J : Finset (Fin N)) (z : Physical N K) :=
  Mosaic.PathSet (sheetRaw s z) (available s) S J

def Missed (s : Sheet N) (S J : Finset (Fin N)) (z : Physical N K)
    (xs : List (Authority N K)) :=
  ∀ r ∈ xs, Closed (sheetRaw s z) S J (sheetRaw s z r.left) (sheetRaw s z r.right)

theorem Meeting.miss (a : Meeting s S ll b n p items u v g A B k q z₀ X)
    (d : Tracked s S J z₀)
    (h : Closed (sheetRaw s z₀) S J (sheetRaw s z₀ (leftLabel u b))
      (sheetRaw s z₀ (rightLabel v b))) :
    Protect g A S (zones (ll++[X])) (zones ll) := by
  refine ⟨by rw [zones_append];exact subset_union_left,?_⟩
  intro F f D m w r i y
  have j := a.window.missed (a.covers.closed (a.visit.now.active.upper z₀) d h)
    (show F ⊆ S.image id by simpa using f) m w r
  have o := m y
  simp only [zones_append,zones_cons,zones_nil,union_empty,a.ends.zone,mem_union,
    mem_insert,mem_singleton] at o
  rcases o with l|rfl|rfl
  · exact l
  · contradiction
  exact (j (w _ y _ a.ends.first.symm)).elim

end
end FastLDMI.Blocking.Tree
