import FastLDMI.Arms.TF.Board

/-! # Formal choices of at most one position per block -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

inductive Virtual (B : Matrix V V K) (v : I → V → K) :
    List (Band I V K) → Finset I → List (Slot V K) → Prop
  | nil : Virtual B v [] ∅ []
  | skip {P a D X} : Virtual B v P a D → Virtual B v (X :: P) a D
  | take {P a D X i} : i ∈ X.via → Virtual B v P a D →
      Virtual B v (X :: P) (insert i a) (⟨B X.site.pivot,v i⟩ :: D)

namespace Virtual
omit [Fintype V] [DecidableEq V] [Fintype I] [Field K]

theorem empty (P : List (Band I V K)) : Virtual B v P ∅ [] := by
  induction P with
  | nil => exact .nil
  | cons _ _ ih => exact .skip ih

theorem available (p : Virtual B v P a D) : Available a P := by
  intro i m
  induction p with
  | nil => simp at m
  | skip _ ih =>
    obtain ⟨X,h,w⟩ := ih m
    exact ⟨X,.tail _ h,w⟩
  | take n _ ih =>
    rcases mem_insert.mp m with rfl|k
    · exact ⟨_,.head _,n⟩
    obtain ⟨X,h,w⟩ := ih k
    exact ⟨X,.tail _ h,w⟩

theorem pad (p : Virtual B v P a D) (R : List (Band I V K)) :
    Virtual B v (P ++ R) a D := by
  induction p with
  | nil => exact empty R
  | skip _ ih => exact .skip ih
  | take m _ ih => exact .take m ih

theorem last (p : Virtual B v P a D) (n : i ∈ X.via) :
    Virtual B v (P ++ [X]) (insert i a) (D ++ [⟨B X.site.pivot,v i⟩]) := by
  induction p with
  | nil => exact .take n .nil
  | skip _ ih => exact .skip ih
  | @take P a D Y j m _ ih =>
    rw [insert_comm]
    exact .take m ih

theorem split (p : Virtual B v (P ++ [X]) a D) :
    Virtual B v P a D ∨ ∃ i ∈ X.via, ∃ b E, Virtual B v P b E ∧
      a = insert i b ∧ D = E ++ [⟨B X.site.pivot,v i⟩] := by
  induction P generalizing a D with
  | nil =>
    cases p with
    | skip h => exact Or.inl h
    | take m h =>
      cases h
      exact Or.inr ⟨_,m,_,_,.nil,rfl,rfl⟩
  | cons Y P ih =>
    cases p with
    | skip h =>
      rcases ih h with y|⟨i,m,b,E,r,rfl,rfl⟩
      · exact Or.inl (.skip y)
      exact Or.inr ⟨i,m,b,E,.skip r,rfl,rfl⟩
    | take n h =>
      rcases ih h with y|⟨i,m,b,E,r,rfl,rfl⟩
      · exact Or.inl (.take n y)
      exact Or.inr ⟨i,m,_,_,.take n r,insert_comm _ _ _,rfl⟩

end Virtual
end FastLDMI.Arms.TF
