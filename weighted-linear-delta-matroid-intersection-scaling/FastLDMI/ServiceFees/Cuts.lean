import FastLDMI.ServiceFees.Decrease

/-! # Recovering every frame boundary from its cost and the flat code -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ServiceSteps
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
open Roster
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Transcript n x y K}

variable {u v u' v' : List (Op n x y K)}

theorem unique_split (a : IntegerAlgorithm) (test : ZeroOracle z)
    (h : u ++ v = u' ++ v')
    (e : bill a test n x y u = bill a test n x y u') :
    u = u' ∧ v = v' := by
  have g : u = u' := by
    rcases List.append_eq_append_iff.mp h with ⟨w,rfl,_⟩ | ⟨w,rfl,_⟩
    · exact (sublist_iff a test <| List.sublist_append_left _ _).mp e
    · exact ((sublist_iff a test <| List.sublist_append_left _ _).mp e.symm).symm
  subst u'
  exact ⟨rfl,List.append_cancel_left h⟩

theorem unique_parts (a : IntegerAlgorithm) (test : ZeroOracle z)
    {p q : List (List (Op n x y K))} (e : p.flatten = q.flatten)
    (f : p.map (bill a test n x y) = q.map (bill a test n x y)) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons => simp at f
  | cons v p ih =>
    cases q with
    | nil => simp at f
    | cons w q =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at f
      rw [List.flatten_cons,List.flatten_cons] at e
      obtain ⟨u,h⟩ := unique_split a test e f.1
      exact congrArg₂ List.cons u (ih h f.2)

def Parts (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (l : List (Op n x y K)) (t : List ℕ) (v : List (List (Op n x y K))) : Prop :=
  v.flatten = l ∧ v.map (bill a test n x y) = t

theorem recover (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (l : List (Detail n x y K)) :
    ∃! v, Parts a test n x y (code l) (l.map (unitCost a test n x y)) v := by
  have h : Parts a test n x y (code l) (l.map (unitCost a test n x y))
      (l.map ResultBlock.code) := by
    refine ⟨List.flatMap_def.symm,?_⟩
    rw [List.map_map]
    rfl
  exact ⟨_,h,fun _ g => unique_parts a test (g.1.trans h.1.symm) (g.2.trans h.2.symm)⟩

end
end FastLDMI.ServiceSteps
