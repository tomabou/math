import FastLDMI.Blocking.Pipe.Tree.Fit

/-! Installing all site circuits in order, with one contiguous allocation per site. -/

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

def stepWork (axis : Axis (Fin N)) (X : Group N K) (z : Physical N K) (t : ℕ) :=
  readNode 2+callWith 7+t+callWith 5+(equip axis X.site X.base X.circuit z).cost+
    fields 2+fields 3+arith1+arith1+callWith 7+formNode 2+produce 3

def nullWork := readNode 0+produce 3

inductive Install (axis : Axis (Fin N)) (g : Fin N → Fin N) (B : Sq K N) (k : ℕ) :
    List (Zone N K) → ℕ → Physical N K → List (Group N K) → ℕ → Physical N K → ℕ → Prop
  | nil {b z₀} : Install axis g B k [] b z₀ [] b z₀ nullWork
  | cons {W b t X z₀ z₁ D ll c z₂ m} {e : TF.Engine (Fin N) K} :
      BuildOne axis g B k W e t →
      (equip axis W b e z₀).value = (X,z₁) →
      Install axis g B k D X.bound z₁ ll c z₂ m →
      Install axis g B k (W::D) b z₀ (X::ll) c z₂ (stepWork axis X z₀ t+m)

variable {z₃ : Physical N K}

theorem Install.same (h : Install axis g B k D b z₀ ll c z₁ m)
    (e : Install axis g B k D b z₀ rr n z₂ j) : ll = rr ∧ c = n ∧ z₁ = z₂ ∧ m = j := by
  induction h generalizing rr n z₂ j with
  | nil => cases e;exact ⟨rfl,rfl,rfl,rfl⟩
  | cons a x _ ih =>
    cases e with
    | cons r y w =>
      obtain ⟨rfl,rfl⟩ := a.same r (DNS.determined _ _ _ _)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (x.symm.trans y)
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih w
      exact ⟨rfl,rfl,rfl,rfl⟩

end
end FastLDMI.Blocking.Tree
