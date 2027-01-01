import FastLDMI.Blocking.Tighten
import Mathlib.Data.List.Nodup

/-! The three ordered scans used to choose the next pair of rows. -/

namespace FastLDMI.Blocking.Root
variable {X K : Type} [DecidableEq X] [Field K]
  {L : List X} {P : X → Prop} {x y : X}

def seek (L : List X) (P : X → Prop) [DecidablePred P] := L.find? (fun x => decide (P x))

structure First (L : List X) (P : X → Prop) (x : X) : Prop where
  test : P x
  inside : x ∈ L
  before : ∀ u, L.idxOf u < L.idxOf x → ¬ P u

theorem first [DecidablePred P] (nd : L.Nodup) (h : seek L P = some x) : First L P x := by
  obtain ⟨t,i,hi,e,b⟩ := List.find?_eq_some_iff_getElem.mp h
  subst x
  refine ⟨of_decide_eq_true t,List.getElem_mem hi,?_⟩
  intro u hu
  rw [nd.idxOf_getElem i hi] at hu
  have q := b _ hu
  simp only [List.getElem_idxOf,Bool.not_eq_true',decide_eq_false_iff_not] at q
  exact q

omit [DecidableEq X] in
theorem seek_none [DecidablePred P] (h : seek L P = none) : ∀ x ∈ L, ¬ P x := by
  simpa [seek,List.find?_eq_none] using h

variable (live : X → Bool) (c : X → X) (w : X → K × K)

def present (u : X) : Prop := live u ∧ w u ≠ 0
def other (a u : X) : Prop := present live w u ∧ c u ≠ c a
def fresh (a u : X) : Prop := live u ∧ cross (w a) (w u) ≠ 0

structure Pick (L : List X) (e f : X) : Prop where
  alive : live e ∧ live f
  member : e ∈ L ∧ f ∈ L
  diff : c e ≠ c f
  independent : cross (w e) (w f) ≠ 0
  preferred : ∀ u, live u → c u ≠ c e → c u ≠ c f →
    (L.idxOf u < L.idxOf e → cross (w u) (w f) = 0) ∧
    (L.idxOf u < L.idxOf f → cross (w e) (w u) = 0)

variable [DecidableEq K]

instance (u : X) : Decidable (present live w u) := by unfold present; infer_instance
instance (a u : X) : Decidable (other live c w a u) := by unfold other; infer_instance
instance (a u : X) : Decidable (fresh live w a u) := by unfold fresh; infer_instance

def winner (a b g : X) : X × X :=
  if cross (w a) (w b) ≠ 0 then (a,b) else if c a ≠ c g then (a,g) else (b,g)

/-- The row inspections of §8.1. All three calls of `seek` are linear
searches. A nonzero pair needs two scalar zero tests. -/
def choose (L : List X) : Option (X × X) :=
  match seek L (present live w) with
  | none => none
  | some a =>
    match seek L (other live c w a) with
    | none => none
    | some b =>
      match seek L (fresh live w a) with
      | none => none
      | some g => some (winner c w a b g)

end FastLDMI.Blocking.Root
