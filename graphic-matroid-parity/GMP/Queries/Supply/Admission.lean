import GMP.Queries.Supply.Prepare
import GMP.Queries.Supply.Past

/-!
# Rowwise conditions for an opening

The width check below is on the maximum pool capacity. The
algorithm still enumerates just the occupied prefix.
-/

namespace GMP.Queries.Supply

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item Entry Guide Tuple)
open Keys (Bit)
open Ordered (Table)

variable {A : Type} {M d : ℕ} {x : Multiset (Row (Item A))}
  {f : Item A → Tuple (d+1)} {P : Item A → Prop}
  {g : Guide A d} {E : Bridge.Config} {q : Table}

theorem card (a : Legal M x) : x.card ≤ M := by
  have sub : (x.map Prod.fst).toFinset ⊆ Finset.range M := by
    intro j hj
    obtain ⟨r,m,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hj)
    exact Finset.mem_range.mpr (a.good _ m)
  have e := Finset.card_le_card sub
  rwa [Multiset.toFinset_card_of_nodup a.distinct,Multiset.card_map,Finset.card_range] at e

structure Admissible (E : Bridge.Config) (g : Guide A d)
    (P : Item A → Prop) (f : Item A → Tuple (d+1)) : Prop where
  size : Anchor.Room d E.h E.M g.C g.L g.H g.K
  positive : 0 < g.H
  seed : ∀ i < E.M, ∀ r, P r → g.seed (i,r,f r)
  fit : ∀ r, P r → r.1 < g.C ∧ Anchor.Within (d+1) (f r) g.L
  space : ∀ x, g.permits x → Anchor.Space E.N g.C g.L g.H g.K x

theorem Admissible.admission (a : Admissible E g P f) (t : Ready g E.h q) :
    Admission E g q P f := by
  intro x l active
  have ok : g.permits (x.map (annotate f)) := by
    intro r hr
    obtain ⟨u,m,rfl⟩ := Multiset.mem_map.mp hr
    exact a.seed _ (l.good _ m) _ (active _ (Multiset.mem_map.mpr ⟨_,m,rfl⟩))
  refine ⟨⟨⟨?_,a.size.token,a.size.node⟩,⟨legal f l,?_⟩,a.positive,t.1,
    t.2.1,a.space _ ok⟩,ok,t.2.2⟩
  · rw [Multiset.card_map]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (card l)) _).trans a.size.width
  · intro r hr
    obtain ⟨u,m,rfl⟩ := Multiset.mem_map.mp hr
    exact a.fit _ (active _ (Multiset.mem_map.mpr ⟨_,m,rfl⟩))

end GMP.Queries.Supply
