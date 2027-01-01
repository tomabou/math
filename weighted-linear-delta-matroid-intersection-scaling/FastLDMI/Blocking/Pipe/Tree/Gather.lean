import FastLDMI.Blocking.Pipe.Tree.ReverseMap

/-! Building the final record list and ordered ticket list with their actual costs. -/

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

theorem gather_spec (f : Forecast N K) :
    (gather f).value = f.columns ∧ (gather f).cost ≤ 50*f.columns.length+50 := by
  have h := reverseMap_spec (n:=5) (fun X => Result.mk (Record.retire X N) (produce 2))
    f.finish.path.reverse [] (by intro i _;exact le_rfl)
  let y := reverseMap (fun X => Result.mk (Record.retire X N) (produce 2)) f.finish.path.reverse []
  have v := concat_cost f.records y.value
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  change y.value = _ ∧ y.cost ≤ _ at h
  unfold y at h v
  simp only [produce,fields,fetch1,returnArgs,pass1,store1] at h v
  simp only [gather,concat_value,Forecast.columns,List.length_append,List.length_map]
  exact ⟨congrArg (List.append f.records) h.1,by obtain ⟨_,w⟩ := h;scalar_charges⟩

def publish : List (Record N K) → Result (List (Authority N K))
  | [] => ⟨[],readNode 0+produce 1⟩
  | .retire .. :: rest =>
    let v := publish rest
    ⟨v.value,readNode 2+readNode 2+callWith 1+v.cost+produce 1⟩
  | .ask r :: rest =>
    let v := publish rest
    ⟨r.ticket::v.value,readNode 2+readNode 1+callWith 1+v.cost+
      fields 4+arith1+2*test1+produce 3+formNode 2+produce 1⟩

theorem publish_spec (l : List (Record N K)) :
    (publish l).value = l.filterMap Record.post ∧ (publish l).cost ≤ 60*l.length+6 := by
  induction l with
  | nil =>
    simp only [publish,List.filterMap_nil,List.length_nil]
    exact ⟨trivial,by scalar_charges⟩
  | cons e l ih =>
    obtain ⟨y,w⟩ := ih
    cases e <;> simp only [publish,List.filterMap_cons,Record.post,y,List.length_cons] <;>
      exact ⟨trivial,by scalar_charges⟩

end
end FastLDMI.Blocking.Tree
