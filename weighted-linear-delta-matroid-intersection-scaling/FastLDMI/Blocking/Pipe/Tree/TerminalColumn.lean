import FastLDMI.Blocking.Pipe.Tree.LinkPort

/-! Both ticket columns are actual coordinate queries, even with pending physical pivots. -/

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

theorem pure_column (a : Arrayed z₀ A p q) (h : u.val < p) (j : Fin N) :
    z₀.table.value j u = A j u := by
  rw [a.rep.real (a.originals u h)]
  simp [dotProduct]

namespace Visit
variable (cert : Visit s S ll b n items p u v)
include cert

theorem terminal {i j w : Fin N} (a : Arrayed z₀ A p q) (h : w.val < p)
    (y : (s i).col = ⟨w,b+1⟩) (m : j ∈ domain S ll) :
    sheetRaw s z₀ i j = A (Route.rowAt S id (owner ll) j) w := by
  rw [sheet_apply,y,if_pos (show opens (s j).row (Numeric.Query.mk w (b+1)) from cert.visible j m),cert.now.rowAt m]
  exact pure_column a h _

theorem reflect {i j j' w : Fin N} (a : Arrayed z₀ A p q) (h : w.val < p)
    (y : (s i).col = ⟨w,b+1⟩) (d : j ∈ S) (t : j' ∈ S) :
    TF.Reflect A (A j) (A j') (bands ll) (Route.pack S j j' (sheetRaw s z₀ i))
      (Star.unitVec K w) := by
  have e (i' : Fin N) (m : i' ∈ S) : sheetRaw s z₀ i i' = A i' w := by
    rw [cert.terminal a h y (mem_union_left _ m),Route.rowAt,if_pos m]
    rfl
  constructor
  · simpa only [Route.pack,Star.dot_unit] using e j d
  · simpa only [Route.pack,Star.dot_unit] using e j' t
  intro Z v i' n'
  obtain ⟨X,x,rfl⟩ := identify v
  have v : i' ∈ domain S ll := mem_union_right _ (label_iff.mpr ⟨X,x,n'⟩)
  have f := TF.Band.mem n'
  have z := cert.now.low x f
  simp only [Route.pack,hide,if_neg z,Star.dot_unit,cert.terminal a h y v,Route.rowAt,
    cert.now.placed.owner_eq cert.now.le x f]

end Visit

end
end FastLDMI.Blocking.Tree
