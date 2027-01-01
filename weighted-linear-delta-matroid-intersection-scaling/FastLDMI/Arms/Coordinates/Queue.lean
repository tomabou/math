import FastLDMI.Arms.Coordinates.Degree

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar Dag Scalar

variable {I V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {f r : V → K} {A : I → Site V K} {D E : Finset I} {v : V}
    {n m b : ℕ}

/-! # Deletion in the first available zero-indegree position -/

variable {M : Fin n → Site V K} {L Z : Finset (Fin n)} {i j k : Fin n}
    {G : Fin n → Fin n → Bool} {a : Fin n → ℕ} {P : List (Site V K)}


def ready (L : Finset (Fin n)) (a : Fin n → ℕ) :
    List (Fin n) → Measured (Option (Fin n))
  | [] => ⟨none,steps [.read,.jump,.write]⟩
  | i :: l =>
    if i ∈ L ∧ a i = 0 then
      ⟨some i,steps [.read,.jump,.read,.read,.jump,.read,.read,.jump,.write,.write]⟩
    else
      let t := ready L a l
      ⟨t.result,t.time+steps [.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.jump,.write]⟩

def next (L : Finset (Fin n)) (a : Fin n → ℕ) := ready L a (List.finRange n)

theorem ready_eq (L : Finset (Fin n)) (a : Fin n → ℕ) (l : List (Fin n)) :
    (ready L a l).result = l.find? (fun i => decide (i ∈ L ∧ a i = 0)) ∧
    (ready L a l).time ≤ 3 + 11*l.length := by
  induction l with
  | nil => simp [ready,steps]
  | cons i l ih =>
    have w := ih.2
    rw [ready,List.find?_cons]
    by_cases b : i ∈ L ∧ a i = 0
    · rw [if_pos b,decide_eq_true b];simp [steps];omega
    rw [if_neg b,decide_eq_false b];simp [ih.1,steps];omega

theorem next_time (L : Finset (Fin n)) (a : Fin n → ℕ) :
    (next L a).time ≤ 3 + 11*n := by
  simpa [next] using (ready_eq L a (List.finRange n)).2

theorem next_mem (e : (next L a).result = some i) : i ∈ L ∧ a i = 0 := by
  rw [next,(ready_eq _ _ _).1] at e
  simpa using List.find?_some e

theorem done_next (e : (next L a).result = none) (k : i ∈ L) : a i ≠ 0 := by
  rw [next,(ready_eq _ _ _).1,List.find?_eq_none] at e
  exact fun q => e i (List.mem_finRange _) (decide_eq_true ⟨k,q⟩)

inductive Queue (M : Fin n → Site V K) (G : Fin n → Fin n → Bool) :
    Finset (Fin n) → (Fin n → ℕ) → List (Site V K) → ℕ → Prop
  | stop {L a} : (next L a).result = none →
      Queue M G L a [] ((next L a).time+steps [.read,.read,.jump,.read,.jump,.write])
  | push {L a i P t} : (next L a).result = some i →
      Queue M G (L.erase i) (remove G a i).result P t →
      Queue M G L a (M i :: P)
        ((next L a).time+(remove G a i).time+t+
          steps [.read,.read,.jump,.read,.jump,.read,.read,.jump,.write,.read,.read,
            .jump,.read,.read,.read,.write,.write])

omit [Fintype V] [DecidableEq V] [Field K] in
theorem queued (M : Fin n → Site V K) (G : Fin n → Fin n → Bool)
    (L : Finset (Fin n)) (a : Fin n → ℕ) :
    ∃ P t, Queue M G L a P t := by
  induction L using Finset.strongInductionOn generalizing a with
  | _ L ih =>
    cases e : (next L a).result with
    | none => exact ⟨_,_,.stop e⟩
    | some i =>
      obtain ⟨P,t,k⟩ := ih _ (erase_ssubset (next_mem e).1) (remove G a i).result
      exact ⟨_,_,.push e k⟩

omit [Fintype V] [DecidableEq V] [Field K] in
theorem Queue.bound (w : Queue M G L a P m) : m ≤ 40*(n+1)*(L.card+1) := by
  induction w with
  | @stop L a _ =>
    have u := next_time L a
    simp only [steps,List.length_cons,List.length_nil]
    nlinarith
  | @push L a i P t e _ ih =>
    have u := next_time L a
    rw [card_erase_add_one (next_mem e).1] at ih
    rw [remove_time]
    simp only [steps,List.length_cons,List.length_nil]
    nlinarith

end FastLDMI.Arms.Coordinates
