import FastLDMI.DTree.Solo

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V} {o : W}
    {J : Stream.Jobs V K k} {σ : V ≃ Fin m} {z : Route.Locus policy J}
    {x : Traverse.State V K} {D L : Finset V} {α : Fin k} {t : ℕ}

/-! # The output law on singletons, physical pairs and exposed old branches -/

theorem Solo.point (s : Solo x L) {a b : ℕ} (v : Traverse.Valid policy x a b)
    (e : x.m h = h) (u : x.m i = h) (d : i ∈ L) :
    x.nodes h = .point := by
  obtain ⟨P,M,p⟩ := v.stored e
  have y {j k : V} (v : x.part h j) (w : x.part h k) : j = k :=
    (s i d j (v.trans u.symm)).trans (s i d k (w.trans u.symm)).symm
  generalize x.nodes h = q at p ⊢
  cases p with
  | point => rfl
  | pair _ f => exact (f.ne (y e f.partner)).elim
  | fork b _ =>
    obtain ⟨j,p,n⟩ := b.split
    exact (n (congrArg _ (y p b.center))).elim
  | held b _ =>
    obtain ⟨j,p,n⟩ := b.old.split
    exact (n (congrArg _ (y p b.old.center))).elim

theorem Solo.choice (s : Solo (z.stage k) L) (r : Stamp (z.stage 0) id D) :
    ∃ θ, Rewrite.Choice (z.stage 0) (D ∪ L) θ := by
  classical
  let x := z.stage 0
  obtain ⟨a,b,v⟩ := z.valid 0
  choose j u w using r
  have h (i : V) (m : x.m i = i) : x.m (j i) = i := (u i).trans m
  have g (i : V) (m : x.m i = i) (n : x.nodes i ≠ .point) (l : V)
      (y : x.m l = i) : l ∈ D ∪ L ↔ l ∈ pattern (j i) i := by
    have d : l ∉ L := fun p => n (s.bottom.point v m y p)
    have p := w i l (y.trans m.symm)
    change (l ∈ D ↔ l ∈ pattern (j i) (x.m i)) at p
    rw [mem_union,or_iff_left d]
    rwa [m] at p
  let θ := fun i => if Rewrite.folded (x.nodes i) then j i else i
  refine ⟨θ,fun i n => ?_,fun i _ n => if_neg n,?_,?_⟩
  · dsimp only [θ]; split
    · exact h i n
    exact n
  · intro i C E m nm l y
    have t : x.nodes i ≠ .point := by rw [show x.nodes i = _ from nm]; simp
    rw [g i m t l y,g i m t i m]
    obtain ⟨P,M,p⟩ := v.stored m
    rw [nm] at p
    cases p with
    | pair _ f =>
      have q := (f.two _).mp (h i m)
      have z' := (f.two _).mp y
      simp only [pattern,mem_symmDiff,mem_singleton]
      grind
  intro i m n l y
  have q : x.nodes i ≠ .point := by
    intro e; rw [show (z.stage 0).nodes i = .point from e] at n; exact n
  dsimp only [θ]
  rw [if_pos n]
  exact g i m q l y

end Root

end
end FastLDMI.DTree
