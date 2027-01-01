import FastLDMI.Blocking.Pipe.Tree.Record

/-! The previous slots and the newly issued slots partition every forecast. -/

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

structure Manifest (p : ℕ) (ll : List (Group N K)) (b n : ℕ)
    (items : List (Record N K)) : Prop where
  separate : items.Pairwise Record.Apart
  limits : ∀ e ∈ items, p ≤ e.beginAt ∧ e.stopAt ≤ n
  prior : ∀ e ∈ items, e.beginAt < b →
    ∃ X ∈ ll, ∃ death, b ≤ death ∧ e = Record.retire X death
  holds : ∀ X ∈ ll, ∃ death, b ≤ death ∧ Record.retire X death ∈ items

theorem Manifest.base (h : Placed p b ll) (y : b ≤ N) :
    Manifest p ll b b (ll.map (fun X => Record.retire X N)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.pairwise_map]
    exact h.ordered.imp fun e => .inl e
  · intro e m
    obtain ⟨X,f,rfl⟩ := List.mem_map.mp m
    exact h.limits X f
  · intro e m _
    obtain ⟨X,f,rfl⟩ := List.mem_map.mp m
    exact ⟨X,f,N,y,rfl⟩
  exact fun X m => ⟨N,y,List.mem_map.mpr ⟨X,m,rfl⟩⟩

theorem smaller (h : Placed p b (ll++[X])) (Y : Group N K) (m : Y ∈ ll) :
    Y.bound ≤ X.base := (List.pairwise_append.mp h.ordered).2.2 _ m _ (.head _)

theorem Manifest.fresh (h : Manifest p (ll++rr) c n items)
    (a : Placed p b (ll++[X])) (f : Placed b c rr)
    (e : Record N K) (m : e ∈ items) :
    e.stopAt ≤ X.base ∨ b ≤ e.beginAt := by
  by_cases d : e.beginAt < c
  · obtain ⟨Y,y,t,_,rfl⟩ := h.prior e m d
    rcases List.mem_append.mp y with l|r
    · exact .inl (smaller a Y l)
    exact .inr (f.limits Y r).1
  exact .inr (f.proper.trans (le_of_not_gt d))

end
end FastLDMI.Blocking.Tree
