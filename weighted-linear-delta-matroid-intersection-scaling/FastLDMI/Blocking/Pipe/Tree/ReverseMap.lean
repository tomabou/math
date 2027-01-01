import FastLDMI.Blocking.Pipe.Tree.Populate

/-! Reading newest-first lists and emitting ordinary chronological lists. -/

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

variable {D₀ D₁ : Type}

def reverseMap (f : D₀ → Result D₁) : List D₀ → List D₁ → Result (List D₁)
  | [],a => ⟨a,readNode 0+produce 1⟩
  | i::is,a =>
    let x := f i
    let y := reverseMap f is (x.value::a)
    ⟨y.value,readNode 2+callWith 1+x.cost+formNode 2+callWith 3+y.cost+produce 1⟩

theorem reverseMap_spec (f : D₀ → Result D₁) (xs : List D₀) (ys : List D₁)
    (b : ∀ i ∈ xs, (f i).cost ≤ n) :
    (reverseMap f xs ys).value = xs.reverse.map (fun i => (f i).value) ++ ys ∧
    (reverseMap f xs ys).cost ≤ xs.length*(n+40)+6 := by
  induction xs generalizing ys with
  | nil =>
    simp only [reverseMap,List.reverse_nil,List.map_nil,List.nil_append,List.length_nil]
    exact ⟨trivial,by scalar_charges⟩
  | cons i is ih =>
    obtain ⟨e,h⟩ := ih ((f i).value :: ys) (fun j k => b j (.tail _ k))
    have t := b i (.head _)
    simp only [reverseMap,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,e,
      List.append_assoc,List.singleton_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact ⟨trivial,by scalar_charges⟩

def gather (f : Forecast N K) :=
  let y := reverseMap (fun X => Result.mk (Record.retire X N) (produce 2)) f.finish.path.reverse []
  let z := concat f.records y.value
  Result.mk z.value (fields 2+fields 3+callWith 3+y.cost+callWith 2+z.cost+produce 1)

end
end FastLDMI.Blocking.Tree
