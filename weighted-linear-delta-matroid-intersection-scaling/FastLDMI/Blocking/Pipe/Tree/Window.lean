import FastLDMI.Blocking.Pipe.Tree.Meeting

/-! Instantiation of the terminal window for every exposed pair. -/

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

namespace Meeting
variable (cert : Meeting s S ll b n p items u v g A B k q z₀ X)
include cert

theorem leftLow : u.val < p := cert.support _ (by simp)

theorem rightLow : v.val < p := cert.support _ (by simp)

theorem values : Interactions (sheetRaw s z₀) S A ll :=
  cert.visit.now.reference (fun _ t => (cert.stock _ t).stored) cert.array.rep

theorem physical :
    Route.Layout g A (zones (ll++[X])) u v (bands ll) (tint ll) (casesOf ll) := by
  have v := cert.visit.now
  exact ⟨cert.clear,by rw [sites_bands];exact cert.layout,cert.ends.first,cert.ends.distinct,
    v.placed.aligned v.le,cert.stock.ready v.placed v.le⟩

theorem window :
    Window g A (zones (ll++[X])) u v (bands ll) (tint ll) (casesOf ll) id
      (sheetRaw s z₀) S (domain S ll) (sheetRaw s z₀ (leftLabel u b))
        (sheetRaw s z₀ (rightLabel v b)) := by
  have y := cert.visit.now
  refine ⟨cert.physical,subset_union_left,fun _ a => disjoint_left.mp cert.outside a,
    fun _ _ _ _ e => e,?_,?_,y.active.upper z₀,fun _ a => y.screen cert.values a,
    fun _ t _ l => cert.visit.reflect cert.array cert.leftLow cert.visit.left t l,
    fun _ t _ l => cert.visit.reflect cert.array cert.rightLow cert.visit.right t l⟩
  · intro i m
    obtain ⟨r,n⟩ := mem_sdiff.mp m
    obtain ⟨Z,a,t⟩ := label_iff.mp ((mem_union.mp r).resolve_left n)
    exact ⟨_,List.mem_map.mpr ⟨_,a,rfl⟩,t⟩
  intro Z m i d
  obtain ⟨Y,h,rfl⟩ := identify m
  exact mem_sdiff.mpr ⟨mem_union_right _ (label_iff.mpr ⟨_,h,d⟩),y.low h (TF.Band.mem d)⟩

end Meeting

end
end FastLDMI.Blocking.Tree
