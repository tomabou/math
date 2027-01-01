import FastLDMI.Arms.Rays

/-! # Exact restrictions of real supports

The predicates allowing local supports are independent. All cut maps
are applied to the original physical input coordinates. No child
choice is lost when the leading plane is taken in the product.
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Arms
open Polar Polar.Bundle Polar.Table

variable {V G K : Type} [Fintype V] [DecidableEq V] [Field K]
    [DecidableEq G] {g : V → G} {h : Heads g}

abbrev Allowed (g : V → G) := ∀ i, Finset (Part g i) → Prop

def offer (h : Heads g) (T : Tables g K) (A : Allowed g) :
    Offers (Part g) (Ports h K) :=
  fun i d p => A i d ∧ (T i).legal d ∧ (T i).Exact d p.plane

def parts (g : V → G) (D : Finset V) (i : G) := cut g i D

theorem parts_subset {s t : Finset V} :
    (∀ i, parts g s i ⊆ parts g t i) ↔ s ⊆ t := by
  constructor
  · intro p i e
    exact (mem_cut g (x := ⟨i,rfl⟩)).mp (p (g i) ((mem_cut g).mpr e))
  exact fun h _ _ k => (mem_cut g).mpr (h ((mem_cut g).mp k))

theorem parts_injective (g : V → G) : Function.Injective (parts g) := by
  intro s t e
  exact Subset.antisymm ((parts_subset (g := g)).mp (by rw [e]; exact fun _ => Subset.rfl))
    ((parts_subset (g := g)).mp (by rw [e]; exact fun _ => Subset.rfl))

theorem restore (g : V → G) (d : ∀ i, Finset (Part g i)) :
    parts g (paste g d) = d := funext (cut_paste g d)

theorem restore_parts (g : V → G) (D : Finset V) :
    paste g (parts g D) = D := parts_injective g (restore g _)

variable [Fintype G] {T : Tables g K} {C : Change V K}
    {A : Allowed g} {D : Finset V}

theorem real_parts (full : ∀ i, (T i).Good (h i)) :
    Real (offer h T A) (accepts h C) (parts g D) ↔
      (∀ i, A i (cut g i D)) ∧ (join g T).legal D ∧
      ∃ P, (join g T).Exact D P ∧ Shows (C * P) ∅ := by
  have safe := fun i => (full i).toSafe
  constructor
  · rintro ⟨p,pass,m⟩
    exact ⟨fun i => (m i).1,fun i => (m i).2.1,product p,
      exact_join safe (fun i => (m i).2.2),pass⟩
  rintro ⟨allow,legal,P,k,pass⟩
  obtain ⟨R,a,r⟩ := split_tight safe legal k
  have offerR (i) : (T i).offers (R i) := ⟨_,legal i,a i⟩
  choose v ray using fun i => (full i).full.lines _ (offerR i)
  let p : ∀ i, Ports h K i := fun i => ⟨R i,v i,(a i).plane,ray i⟩
  exact ⟨p,((r.map C).test _).mpr pass,fun i => ⟨allow i,legal i,a i⟩⟩

omit [Fintype G] in
theorem offer_invariant {i : G} {D : Finset (Part g i)}
    {x y : Ports h K i} (a : offer h T A i D x) (b : offer h T A i D y)
    (r : Part g i → K) : tests h K i x r ↔ tests h K i y r :=
  x.read_equiv y (Layer.unique a.2.2 b.2.2) r

end FastLDMI.Arms
