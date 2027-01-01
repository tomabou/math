import FastLDMI.Reef.List

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Reef
open Arms Dag TJ TJ.Cull Wave
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
open Dag.Scalar

variable {E : Type} {l t : List E} {d : E → Column I K} {f : E → Bool}
    {r : Note I K} {w u : List (E × Note I K)} {e : E}
    {m a a' : ℕ} {s' z' : State I}


def extras (w : List (E × Note I K)) :=
  w.filter fun r => !r.2.regular

def work (w : List (E × Note I K)) := (w.map (fun r => Dag.Work r.2.raw)).sum

theorem cells_le (A : Finset I) (s : State I) : (cells A s).card ≤ Fintype.card I :=
  card_le_univ _

namespace Log
variable (h : Log C A p k d f s w z n)
include h

theorem valid : Wave.Valid C A k s ∧ Wave.Valid C A k z := by
  induction h with
  | nil m => exact ⟨m,m⟩
  | cons v _ ih =>
    cases v with
    | made e => exact ⟨e.start,ih.2⟩

theorem budget :
    work w ≤ n ∧ n + 16*(cells A z).card ≤ 16*(cells A s).card + 28*w.length ∧
    work (extras w) + 44*(cells A z).card ≤ 44*(cells A s).card ∧
    (extras w).length + (cells A z).card ≤ (cells A s).card := by
  induction h with
  | nil => simp [work,extras]
  | @cons s e r z a t u b j h ih =>
    obtain ⟨y,v,_,_,q,_⟩ := j.budget
    simp only [work,extras,List.length_cons,List.map_cons,List.sum_cons,
      List.filter_cons,Bool.not_eq_true] at ih ⊢
    unfold stable at q
    split
    · next l =>
      have z₁ : ¬(cells A s).card ≤ (cells A z).card := fun w => by simp [q.mpr w] at l
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
    next l =>
      have h₁ : (cells A z).card ≤ (cells A s).card := by
        cases j with
        | made m => exact card_le_card m.subset
      omega

theorem bound : n ≤ 16*Fintype.card I+28*w.length ∧
    work (extras w) ≤ 44*Fintype.card I ∧ (extras w).length ≤ Fintype.card I := by
  have := h.budget
  have := cells_le A s
  omega

theorem member (e : E) (r : Note I K) (m : (e,r) ∈ w) :
    ∃ a s z, Stamp C A p k s (d e) (f e) r z a ∧ a ≤ 16*Fintype.card I+28 := by
  induction h with
  | nil => contradiction
  | cons j _ ih =>
    rcases List.mem_cons.mp m with v|v
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj v
      exact ⟨_,_,_,j,(Nat.le_of_add_right_le j.budget.1).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (cells_le ..)) _)⟩
    exact ih v

end Log


end
end FastLDMI.Reef
