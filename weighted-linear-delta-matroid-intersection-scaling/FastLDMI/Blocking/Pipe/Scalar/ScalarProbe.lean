import FastLDMI.Blocking.Pipe.Scalar.GridBudget

/-! Uniform scalar reads of a column handle. Resident handles share zero corrections, and delayed handles retain their original factor references. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace RestorePlan
variable {δ : ℕ} {ρ : I → K} {aPlan : Plan I K} {M P₀ P₁ : Finset I}

structure Handle (I K : Type) (δ : ℕ) where
  base : I → K
  first : Fin δ → K
  second : I → Fin δ → K

namespace Handle
variable (r : Handle I K δ)

def denote (i : I) := r.base i + ∑ j, r.first j * r.second i j

def fold (i : I) : List (Fin δ) → Result K
  | [] => ⟨r.base i,test1+fields 2+produce 1⟩
  | j::js =>
    let t := fold i js
    ⟨t.value+r.first j*r.second i j,
      readNode 2+callWith 3+t.cost+fields 5+2*arith1+produce 1⟩

def get (i : I) := fold r i (List.finRange δ)

theorem fold_value (i : I) (xs : List (Fin δ)) :
    (fold r i xs).value = r.base i + (xs.map fun j => r.first j*r.second i j).sum := by
  induction xs with
  | nil => simp [fold]
  | cons j js ih =>
    simp only [fold,ih,List.map_cons,List.sum_cons]
    abel

theorem fold_time (i : I) (xs : List (Fin δ)) :
    (fold r i xs).cost =
    xs.length*(readNode 2+callWith 3+fields 5+2*arith1+produce 1) + test1+fields 2+produce 1 := by
  induction xs with
  | nil => simp [fold]
  | cons j js ih =>
    simp only [fold,ih,List.length_cons]
    scalar_charges

theorem get_value (i : I) : (r.get i).value = r.denote i := by
  rw [get,fold_value,denote]
  congr 1


def resident (x : I → K) (d : ℕ) : Handle I K d := ⟨x,0,0⟩

@[simp] theorem resident_denote (x : I → K) (d : ℕ) : (resident x d).denote = x := by
  funext i;simp [resident,denote]

end Handle

def probe (depth : ℕ) (x : I → K) (i : I) := (Handle.resident x depth).get i

theorem probe_eq (r : Handle I K δ) (i : I) : probe δ r.denote i = r.get i := by
  rw [probe]
  cases h₀ : (Handle.resident r.denote δ).get i with
  | mk y s =>
    cases h₁ : r.get i with
    | mk y' s' =>
      have v := congrArg MM.Result.value h₀
      have v' := congrArg MM.Result.value h₁
      have d := congrArg MM.Result.cost h₀
      have d' := congrArg MM.Result.cost h₁
      simp only [Handle.get_value,Handle.resident_denote] at v v'
      simp only [Handle.get,Handle.fold_time] at d d'
      exact congrArg₂ MM.Result.mk (v.symm.trans v') (d.symm.trans d')

theorem probe_value (d : ℕ) (x : I → K) (i : I) : (probe d x i).value = x i := by
  simp [probe,Handle.get_value]

theorem probe_cost (d : ℕ) (x : I → K) (i : I) : (probe d x i).cost ≤ 25*(d+1) := by
  simp only [probe,Handle.get,Handle.fold_time,List.length_finRange]
  scalar_charges

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
