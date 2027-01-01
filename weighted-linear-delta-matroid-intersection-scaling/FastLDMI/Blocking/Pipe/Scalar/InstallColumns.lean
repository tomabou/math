import FastLDMI.Blocking.Pipe.Scalar.ColumnMaterial

/-! A writable cache receives one handle per column. Duplicate requests agree, and all other slots retain their old contents. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : Processor} {d : Curve.Sizes}

abbrev Table (n : ℕ) (K : Type) := Fin n → Fin n → K

def install : List (Fin n) → List (Fin n → K) → Table n K → Result (Table n K)
  | [],_,y => ⟨y,test1+produce 1⟩
  | _::_,[],y => ⟨y,2*test1+produce 1⟩
  | i::is,v::vs,y =>
    let t := install is vs (Function.update y i v)
    ⟨t.value,2*readNode 2+store1+callWith 3+t.cost+produce 1⟩

theorem install_cost (ids : List (Fin n)) (vs : List (Fin n → K)) (y : Table n K) :
    (install ids vs y).cost ≤ 30*(ids.length+1) := by
  induction ids generalizing vs y with
  | nil => simp only [install];scalar_charges
  | cons i is ih =>
    cases vs with
    | nil => simp only [install];scalar_charges
    | cons v vs =>
      have h := ih vs (Function.update y i v)
      simp only [install,List.length_cons];scalar_charges

theorem install_value (ids : List (Fin n)) (A y : Table n K) (i : Fin n) :
    (install ids (ids.map A) y).value i = if i ∈ ids then A i else y i := by
  induction ids generalizing y with
  | nil => simp [install]
  | cons j js ih =>
    simp only [install,List.map_cons,ih,List.mem_cons,Function.update_apply]
    by_cases e : i = j
    · simp [e]
    simp [e]

def stores (A y : Table n K) (C : Finset (Fin n)) := ∀ i ∈ C, y i = A i

theorem install_stores {A y : Table n K} {C : Finset (Fin n)}
    (h : stores A y C) (ids : List (Fin n)) :
    stores A (install ids (ids.map A) y).value (C ∪ ids.toFinset) := by
  intro i hi
  rw [install_value]
  split
  · rfl
  next e => exact h i ((mem_union.mp hi).resolve_right (mt List.mem_toFinset.mp e))

def issue (s : Processor) (b j : ℕ) (u : Buffer V W K) (a : Aperture n V W)
    (q : Request (Fin n) D) (y : Table n K) :=
  let z := fetch s b j u a q.columns
  let t := install q.columns z.value y
  Result.mk t.value (fetch1+callWith 6+z.cost+callWith 3+t.cost+produce 1)

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
