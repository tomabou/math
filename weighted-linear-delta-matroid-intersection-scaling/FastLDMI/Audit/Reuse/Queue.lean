import FastLDMI.Audit.Reuse.Inspect
import FastLDMI.Arms.Coordinates.Pour
import FastLDMI.Gale.Arrange

/-! # Building the adjacency and degree tables once

The queue receives the same adjacency table that served to count
incoming arcs. Its own clock is added after both construction costs.
The two callers differ in the source of their live masks. -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Reuse
open Arms Arms.Dag Arms.Coordinates
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {xs : List V} {s u : Finset V} {P : List (Arms.Site V K)} {n k : ℕ}

def drain (B : Matrix V V K) (M : Fin n → Arms.Site V K) (L : Finset (Fin n))
    (P : List (Arms.Site V K)) (k : ℕ) : Prop :=
  let g := Coordinates.graph B M L
  let a := initial g.result L
  ∃ t, Queue M g.result L a.result P t ∧ k = g.time + a.time + t

omit [DecidableEq V] in
theorem arrange_exact {M : Fin n → Arms.Site V K} :
    Gale.Arrange B M P k ↔
      ∃ t, drain B M univ P t ∧
        k = t + steps [.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.jump,.write] := by
  constructor
  · intro e
    cases e with
    | run c => exact ⟨_,⟨_,c,rfl⟩,rfl⟩
  · rintro ⟨_,⟨_,c,rfl⟩,rfl⟩
    exact .run c

theorem survey_length {a : Answer V K} (e : survey h B f xs a k) :
    a.1 = xs.length := by
  unfold survey at e
  rw [Closures.localize_exact] at e
  obtain ⟨_,_,_,_,rfl,_⟩ := e
  rfl

def ordered (h : V → V) (B : Matrix V V K) (f : V → K) (xs : List V)
    (P : List (Arms.Site V K)) (u : Finset V) (k : ℕ) : Prop :=
  ∃ a j t, survey h B f xs a j ∧ drain B a.2.labels a.2.live P t ∧ u = a.2.rest ∧
    k = j + t + steps [.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.jump,.read,
      .jump,.read,.write,.write]

theorem pour_exact (e : xs = order d s) :
    Pour d h B s f P u k ↔ ordered h B f xs P u k := by
  subst xs
  constructor
  · intro a
    cases a with
    | order c q =>
      refine ⟨_,_,_,(inspect_exact rfl).mp c,⟨_,q,rfl⟩,rfl,?_⟩
      simp only [Nat.add_assoc]
  · rintro ⟨⟨m,R⟩,j,t,c,q,rfl,rfl⟩
    have w : m = (order d s).length := survey_length c
    subst m
    obtain ⟨k',q,rfl⟩ := q
    simp only [← Nat.add_assoc]
    exact .order ((inspect_exact rfl).mpr c) q

end
end FastLDMI.Audit.Reuse
