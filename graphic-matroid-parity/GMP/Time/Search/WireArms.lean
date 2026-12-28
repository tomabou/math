import GMP.Time.Search.WireZones

/-!
# Exact five-slot decoding of every traversal record
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store}

open Cliff

structure Set (a : Site) (N K H : ℕ) (m : Canopy.Store) : Prop where
  valid : a.Valid N K H
  positive : 0 < a.base
  records : Canopy.Records a.tree a.height m

theorem Set.given (g : Set a N K H m) (n : a.tree.node i) :
    Given a N K H i m := ⟨g.valid,n,g.positive,g.records⟩

def chosen (a : Site) (q : Ink) (x : ℕ) (y : Pattern) (z : Zone) (j : ℕ) : Relation :=
  if z.1 then channel a (a.tree.base z.2.1+j) x y true true q
  else fun u v => j = 0 ∧ sink x (a.openOut q y z) u v

theorem chosen_iff {z : Zone} (g : a.readsZone q z) (x : ℕ) (y : Pattern) (u v : Pin) :
    sink x (a.openOut q y z) u v ↔ ∃ j < 5, chosen a q x y z j u v := by
  rcases z with ⟨(_|_),i,d⟩
  · exact ⟨fun w => ⟨0,by decide,rfl,w⟩,fun ⟨_,_,_,w⟩ => w⟩
  change Atlas.branch a.board a.tree (marks a.board q) i at g
  simp only [sink,Site.openOut,ite_true]
  constructor
  · rintro ⟨⟨j,⟨_,n,b⟩,m,p⟩,r⟩
    refine ⟨j-a.tree.base i,by omega,?_⟩
    simp only [chosen,ite_true,Nat.add_sub_of_le n]
    exact ⟨⟨fun _ => m,p⟩,r⟩
  rintro ⟨j,h,⟨m,p⟩,r⟩
  exact ⟨⟨a.tree.base i+j,⟨g.2.1,by omega,by omega⟩,m rfl,p⟩,r⟩

theorem zone_spec (g : Set a N K H m) {z : Zone} (u : a.readsZone q z)
    (p : validInk N q) (x : ℕ) (y : Pattern) :
    zones.Copies (env a m x y q,z) 5 16573 (chosen a q x y z) := by
  intro j h
  rcases z with ⟨(_|_),i,d⟩
  · change Segment a.board a.tree (marks a.board q) a.height i d at u
    have w := via_spec (g.given u.node) ⟨u.index,u.depth⟩ j x y q
    by_cases c : j = 0
    · have d := w.2
      simp only [zones,fire,Cost.branch,Cost.eq,ret,c,decide_true,Bool.false_eq_true,
        ite_false,ite_true,chosen]
      exact ⟨w.1.change (by simp),by omega⟩
    simp only [zones,fire,Cost.branch,Cost.eq,ret,c,decide_false,Bool.false_eq_true,
        ite_false,cleared_eq,chosen]
    exact ⟨Sends.mute (by simp),by decide⟩
  change Atlas.branch a.board a.tree (marks a.board q) i at u
  have w := arm_spec (g.given u.1) u.2.1 h p x d y
  refine ⟨w.1,?_⟩
  simp only [zones,fire,Cost.branch,ret,ite_true]
  have := w.2
  omega

end GMP.Search.Wire.Print

