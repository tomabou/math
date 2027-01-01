import FastLDMI.Blocking.Pipe.Tree.Window

/-! A physical forecast ticket realizes all hypotheses of the optimal reverse-lex terminal route. -/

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

theorem linked :
    Linked g A (zones (ll++[X])) u v (bands ll) (tint ll) (casesOf ll) id (owner ll)
      (sheetRaw s z₀) S (domain S ll) (sheetRaw s z₀ (leftLabel u b))
        (sheetRaw s z₀ (rightLabel v b)) := by
  have z := cert.visit
  have y := z.now
  refine ⟨cert.window,?_,?_,?_,?_,fun _ m => z.terminal cert.array cert.leftLow z.left m,
    fun _ m => z.terminal cert.array cert.rightLow z.right m⟩
  · intro Z m i a
    obtain ⟨Y,h,rfl⟩ := identify m
    exact y.placed.owner_eq y.le h a
  · intro Z m
    obtain ⟨Y,h,rfl⟩ := identify m
    exact ⟨_,_,_,y.placed.place y.le h,(cert.stock _ h).suits.flag⟩
  · intro Z m i a j c
    obtain ⟨Y,h,rfl⟩ := identify m
    have e := y.duplicate h a c z₀
    exact ⟨e _,e _,e⟩
  intro Z m i a j c
  obtain ⟨Y,h,rfl⟩ := identify m
  exact y.entry h a c cert.values cert.layout cert.stock

theorem covers :
    Active.At (sheetRaw s z₀) (available s) S (domain S ll)
      (sheetRaw s z₀ (leftLabel u b)) (sheetRaw s z₀ (rightLabel v b)) :=
  cert.visit.active z₀

end Meeting

end
end FastLDMI.Blocking.Tree
