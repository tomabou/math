import FastLDMI.Blocking.Pipe.Tree.Step

/-! The active columns and all newly posted columns are paid for by their disjoint intervals. -/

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

theorem Materialized.active_interval (c : Materialized s S items) (m : Manifest p ll b n items)
    (w : n ≤ N) (a : u ∈ available s) (h : u ∉ S) :
    u.val < n ∧ (u.val < b → u ∈ labelsOf ll) := by
  rw [mem_available] at a
  by_cases v : ∃ e ∈ items, e.covers u
  · obtain ⟨e,y,g⟩ := v
    have z := m.limits _ y
    refine ⟨g.2.trans_le z.2,fun d => ?_⟩
    obtain ⟨X,v,t,_,rfl⟩ := m.prior _ y (g.1.trans_lt d)
    have l : X.bound ≤ N := z.2.trans w
    rw [c.filled _ y _ g] at a
    rcases mem_insert.mp ((retire_covered l t).mp g) with r|r
    · rw [show u = X.cap from r,cap_slot l] at a
      cases a
    exact label_iff.mpr ⟨_,v,r⟩
  rw [c.untouched u (fun _ y r => v ⟨_,y,r⟩),rest,if_neg h] at a
  cases a

theorem Materialized.total (c : Materialized s S items) (m : Manifest p ll b b items)
    (a : Placed p b ll) (h : Below p S) (e : b ≤ N) :
    available s = domain S ll := by
  have y : Scene s S ll b b items p := ⟨a,h,le_rfl,e,c.view m h,m⟩
  apply Subset.antisymm _ y.contained
  intro i w
  by_cases v : i ∈ S
  · exact mem_union_left _ v
  obtain ⟨l,t⟩ := c.active_interval m e w v
  exact mem_union_right _ (t l)

end
end FastLDMI.Blocking.Tree
