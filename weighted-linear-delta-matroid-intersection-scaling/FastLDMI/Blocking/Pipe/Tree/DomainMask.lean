import FastLDMI.Blocking.Pipe.Tree.Present

/-! A mask of actual nonterminal and terminal rows by an explicit scan of the live stack. -/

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

def domainMask (S : Finset (Fin N)) (ll : List (Group N K)) :=
  let v := reverseMap (fun X => Result.mk (Record.retire X N) (produce 2)) ll.reverse []
  let y := populate S v.value
  Result.mk (available y.value) (callWith 3+v.cost+callWith 2+y.cost+produce 1)

theorem domainMask_spec (a : Placed p b ll) (h : Below p S) (e : b ≤ N) :
    (domainMask S ll).value = domain S ll ∧ (domainMask S ll).cost ≤ 500*N+120 := by
  have r := reverseMap_spec (n:=5) (fun X => Result.mk (Record.retire X N) (produce 2))
    ll.reverse [] (by intro i _;exact le_rfl)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at r
  have m := Manifest.base a e
  have v : Materialized (populate S (ll.map (fun X => Record.retire X N))).value S
      (ll.map (fun X => Record.retire X N)) :=
    ⟨fun _ t _ k => populate_at m.separate t k S,fun _ k => populate_none k S⟩
  simp only [domainMask,r.1]
  refine ⟨v.total m a h e,?_⟩
  have u := populate_cost S (ll.map (fun X => Record.retire X N))
  rw [List.length_map,List.map_map] at u
  change _ ≤ 180 * mass ll + _ + _ + _ at u
  have t := a.count
  have k := mass_length ll
  obtain ⟨_,w⟩ := r
  simp only [produce,fields,fetch1,returnArgs,pass1,store1] at w
  scalar_charges

end
end FastLDMI.Blocking.Tree
