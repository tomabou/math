import FastLDMI.Blocking.Pipe.Tree.Extent

/-! A structure of arrays, addressed by one label. Lens and bit mask are views of its stored fields. -/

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

structure Entry (N : ℕ) where
  row : Numeric.Port (Fin N)
  col : Numeric.Query (Fin N)
  used : Bool

abbrev Sheet (N : ℕ) := Fin N → Entry N

def sheetLens (s : Sheet N) : Aperture N (Fin N) (Fin N) :=
  ⟨fun i => (s i).row,fun i => (s i).col⟩

def available (s : Sheet N) := univ.filter (fun i => (s i).used)

@[simp] theorem mem_available {s : Sheet N} : u ∈ available s ↔ (s u).used := by
  simp [available]

def sheetRaw (s : Sheet N) (z : Physical N K) := Numeric.matrix z.table (sheetLens s)

theorem sheet_apply (s : Sheet N) (z : Physical N K) (i j : Fin N) :
    sheetRaw s z i j = if opens (s j).row (s i).col then
      z.table.value (s j).row.site (s i).col.site else 0 := rfl

def rest (S : Finset (Fin N)) (i : Fin N) : Entry N :=
  if i ∈ S then ⟨⟨i,0,N⟩,⟨i,0⟩,true⟩ else ⟨⟨i,0,0⟩,⟨i,0⟩,false⟩

def Record.slot (i : Fin N) : Record N K → Entry N
  | .retire X d =>
    if i.val = X.base then
      ⟨⟨i,0,0⟩,⟨X.site.pivot,X.stamp⟩,false⟩
    else
      ⟨⟨X.site.pivot,X.stamp,d⟩,⟨X.query i,X.stamp⟩,true⟩
  | .ask r =>
    ⟨⟨i,0,0⟩,⟨if i.val = r.date then r.left else r.right,r.date+1⟩,false⟩

def clearSheet (S : Finset (Fin N)) :=
  tabulate (Bound.given N) fun i =>
    Result.mk (rest S i) (fetch1+test1+produce 3+produce 2+produce 3)

theorem clearSheet_spec (S : Finset (Fin N)) :
    (clearSheet S).value = rest S ∧ (clearSheet S).cost ≤ 40*N+10 := by
  simp only [clearSheet,MM.tabulate_uniform,MM.loopCost]
  exact ⟨trivial,by scalar_charges⟩

end
end FastLDMI.Blocking.Tree
