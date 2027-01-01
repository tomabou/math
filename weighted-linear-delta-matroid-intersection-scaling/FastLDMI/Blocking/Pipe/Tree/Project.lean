import FastLDMI.Blocking.Pipe.Tree.StackPush

/-! Deterministic finite forecast on a physical stack. -/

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

inductive Project (axis : Axis (Fin N)) (g : Fin N → Fin N) (B : Sq K N)
    (k quota : ℕ) : ℕ → Stack N K → Forecast N K → ℕ → Prop
  | nil {acc b z} :
      Project axis g B k quota acc ⟨[],b,z⟩ (.empty ⟨[],b,z⟩) (readNode 0+produce 2)
  | halt {acc ll X b z} : ¬proceed quota acc X.size →
      Project axis g B k quota acc ⟨ll++[X],b,z⟩ (.empty ⟨ll++[X],b,z⟩) (endWork 2)
  | grow {acc ll X b z rr c w t f m} :
      proceed quota acc X.size → 2 < X.size →
      Expand axis g B k X.site.zone b z rr c w t →
      Project axis g B k quota (acc+X.size) ⟨(pushAll ll rr).value,c,w⟩ f m →
      Project axis g B k quota acc ⟨ll++[X],b,z⟩ (f.prepend X b) (growWork ll rr t + m)
  | leaf {acc ll X b z u v f m} :
      proceed quota acc X.size → X.size ≤ 2 → Coordinates.order axis X.site.zone = [u,v] →
      Project axis g B k quota (acc+2) ⟨ll,b+2,z⟩ f m →
      Project axis g B k quota acc ⟨ll++[X],b,z⟩ (f.post X ⟨ll,u,v,b⟩) (askWork+m)

theorem all_last (l : List (Group N K)) :
    l = [] ∨ ∃ ll X, l = ll ++ [X] := by
  induction l using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton l X ih => exact .inr ⟨_,_,rfl⟩

end
end FastLDMI.Blocking.Tree
