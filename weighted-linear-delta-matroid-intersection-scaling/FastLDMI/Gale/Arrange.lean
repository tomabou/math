import FastLDMI.Gale.Queue
import FastLDMI.Arms.Coordinates.Unique

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f : V → K} {n m b : ℕ}
open Arms.Coordinates
variable {M : Fin n → Site V K} {L Z : Finset (Fin n)} {i j k : Fin n}
    {G : Fin n → Fin n → Bool} {a : Fin n → ℕ} {P : List (Site V K)}


open Dag Scalar
theorem total (u : Web h B s M L) :
    ∑ i ∈ L, (M i).zone.card ≤ s.card := by
  have w : (L : Set (Fin n)).PairwiseDisjoint (fun i => (M i).zone) :=
    fun i m j n d => u.disjoint i m j n d
  rw [← card_biUnion w]
  apply card_le_card
  intro v y
  obtain ⟨i,m,k⟩ := mem_biUnion.mp y
  exact u.sub _ m k

variable [DecidableEq K]
theorem one_row (w : Web h B s M L) (i : Fin n) :
    (table n (edge B M L i)).time ≤ 3+32*n+15*s.card := by
  have e := total w
  have a := Finset.sum_le_sum (s := univ) (fun j _ => edge_time B M L i j)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← sum_filter,
    ← mul_sum] at a
  simp only [filter_mem_eq_inter,univ_inter] at a
  rw [table_time]
  omega

theorem graph_bound (w : Web h B s M L) :
    (Coordinates.graph B M L).time ≤ 60*(n+1)*(s.card+n+1) := by
  have e := table_bound (fun i => table n (edge B M L i)) (one_row w)
  unfold Coordinates.graph
  exact e.trans (by nlinarith)

abbrev degs (B : Matrix V V K) (M : Fin n → Site V K) :=
  initial (Coordinates.graph B M univ).result univ

inductive Arrange (B : Matrix V V K) (M : Fin n → Site V K) :
    List (Site V K) → ℕ → Prop
  | run {P k} : Queue M (Coordinates.graph B M univ).result univ (degs B M).result P k →
      Arrange B M P ((Coordinates.graph B M univ).time + (degs B M).time + k +
        steps [.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.jump,.write])

omit [Fintype V] [DecidableEq V] in
theorem arrange (B : Matrix V V K) (M : Fin n → Site V K) :
    ∃ P m, Arrange B M P m := by
  obtain ⟨_,_,z⟩ := Coordinates.queued M (Coordinates.graph B M univ).result univ (degs B M).result
  exact ⟨_,_,.run z⟩

omit [Fintype V] [DecidableEq V] in
theorem Arrange.same {Q : List (Site V K)} (a : Arrange B M P m)
    (b₀ : Arrange B M Q b) : P = Q ∧ m = b := by
  cases a with
  | run e =>
    cases b₀ with
    | run g =>
      obtain ⟨rfl,rfl⟩ := e.same g
      exact ⟨rfl,rfl⟩

theorem Arrange.correct (a : Arrange B M P m) (w : View h B s f M univ)
    (l : ∀ v, v ∈ u ↔ v ∈ s ∧ dark M univ v) :
    Gale.Ordered h B s M univ P u ∧ m ≤ 150*(n+1)*(s.card+n+1) := by
  cases a with
  | run z =>
    refine ⟨queued z w (graph_match _ _ _) (initial_eq _ _) Subset.rfl
      Subset.rfl w.sub (fun _ y _ => y) l,?_⟩
    have g := graph_bound w.web
    have k := initial_time (Coordinates.graph B M univ).result univ
    have r := z.bound
    rw [card_univ,Fintype.card_fin] at r
    unfold degs
    simp only [steps,List.length_cons,List.length_nil]
    nlinarith


end
end FastLDMI.Gale
