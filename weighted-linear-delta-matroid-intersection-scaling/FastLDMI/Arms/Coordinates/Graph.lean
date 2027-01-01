import FastLDMI.Arms.Coordinates.Inspect

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar Dag Scalar

variable {I V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {f r : V → K} {A : I → Site V K} {D E : Finset I} {v : V}
    {n m b : ℕ}

/-! # Building the contact graph in quadratic scalar time -/

variable {M : Fin n → Site V K} {L Z : Finset (Fin n)} {i j k : Fin n}
    {G : Fin n → Fin n → Bool} {a : Fin n → ℕ} {P : List (Site V K)}


theorem total_parts (u : Network h B s A D) :
    ∑ i ∈ D, (A i).zone.card ≤ s.card := by
  have w : (D : Set I).PairwiseDisjoint (fun i => (A i).zone) :=
    fun i m j n d => u.disjoint i m j n d
  rw [← card_biUnion w]
  apply card_le_card
  intro v y
  obtain ⟨i,m,k⟩ := mem_biUnion.mp y
  exact u.sub _ m k

variable [DecidableEq K]

def edge (B : Matrix V V K) (M : Fin n → Site V K)
    (L : Finset (Fin n)) (i j : Fin n) : Measured Bool :=
  let t := steps [.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.write]
  if i ∈ L ∧ j ∈ L ∧ i ≠ j then
    let r := Route.quiet (M j) (B (M i).pivot)
    ⟨!r.result,t+r.time+steps [.read,.read,.read,.read,.read,.jump,.read,.write]⟩
  else ⟨false,t⟩

def graph (B : Matrix V V K) (M : Fin n → Site V K) (L : Finset (Fin n)) :=
  table n (fun i => table n (edge B M L i))

def Match (B : Matrix V V K) (M : Fin n → Site V K) (L : Finset (Fin n))
    (G : Fin n → Fin n → Bool) :=
  ∀ i ∈ L, ∀ j ∈ L, G i j = true ↔ arc B M i j

section
omit [Fintype V] [DecidableEq V]

theorem graph_match (B : Matrix V V K) (M : Fin n → Site V K) (L : Finset (Fin n)) :
    Match B M L (graph B M L).result := by
  intro i k j m
  simp only [graph,table_result,edge,k,m,true_and,arc,Site.feeds]
  by_cases y : i = j
  · simp [y]
  simp [y,← Bool.not_eq_true,(Route.quiet_eq _ _).1]

theorem edge_time (B : Matrix V V K) (M : Fin n → Site V K) (L : Finset (Fin n))
    (i j : Fin n) :
    (edge B M L i j).time ≤ 23 + (if j ∈ L then 15*(M j).zone.card else 0) := by
  unfold edge
  split
  · rename_i h
    simp [h.2.1,steps,(Route.quiet_eq _ _).2];omega
  simp [steps]; omega

end

theorem edge_row (w : Network h B s M L) (k : s.card ≤ n) (i : Fin n) :
    (table n (edge B M L i)).time ≤ 3+47*n := by
  have e := total_parts w
  have a := Finset.sum_le_sum (s := univ) (fun j _ => edge_time B M L i j)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← sum_filter,
    ← mul_sum] at a
  simp only [filter_mem_eq_inter,univ_inter] at a
  rw [table_time]
  omega

theorem graph_time (w : Network h B s M L) (k : s.card ≤ n) :
    (graph B M L).time ≤ 60*(n+1)^2 := by
  have e := table_bound (fun i => table n (edge B M L i)) (edge_row w k)
  unfold graph
  exact e.trans (by nlinarith)

end FastLDMI.Arms.Coordinates
