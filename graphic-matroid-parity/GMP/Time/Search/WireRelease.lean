import GMP.Time.Search.WireTerminal

/-!
# Combining fixed batches of scalar send decisions
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store}

namespace Press

variable {E : Type} (p : Press E)

def Copies (e : E) (n c : ℕ) (P : ℕ → Relation) :=
  ∀ i < n, Sends (p.emit (e,i)).1 (P i) ∧ (p.emit (e,i)).2 ≤ c

variable {p} {e : E} {n c : ℕ} {P : ℕ → Relation} {R : Relation}

theorem Copies.bundle (w : p.Copies e n c P)
    (r : ∀ u v, R u v ↔ ∃ j < n, P j u v) : Bundle (p.lists e n) R := by
  constructor
  · intro l a b
    obtain ⟨j,q,rfl⟩ := List.mem_map.mp a
    have t := List.mem_range.mp q
    obtain ⟨u,v,y,h⟩ := (w j t).1.legal b
    exact ⟨u,v,y,(r _ _).mpr ⟨j,t,h⟩⟩
  intro u v x
  obtain ⟨j,q,h⟩ := (r _ _).mp x
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr q,(w _ q).1.all h⟩

theorem Copies.paid (w : p.Copies e n c P)
    (r : ∀ u v, R u v ↔ ∃ j < n, P j u v) (x : Batch) :
    ∃ y d, p.sweep ((e,n),x) = ((e,y),d) ∧ Added x y R ∧
      d+y.size ≤ x.size+2+n*(c+8) := by
  obtain ⟨y,d,b,g,q⟩ := p.spec (c:=c) e x n (fun i t => (w _ t).2) (w.bundle r)
  refine ⟨y,d,b,g,?_⟩
  obtain ⟨z,f,v,h,_⟩ := p.loop_eq (c:=c) e x n n le_rfl (fun i t => (w _ t).2)
  have eq : y = z := by
    simp only [Press.sweep,Cost.bind,v,ret,Prod.mk.injEq,true_and] at b
    exact b.1.symm
  have len := congrArg List.length h
  simp only [List.length_append,Press.lists,List.length_map,List.length_range,
    Array.length_toList] at len
  rw [eq,len,show c+8 = (c+7)+1 by omega,Nat.mul_add n _ 1,Nat.mul_one]
  omega

end Press

end GMP.Search.Wire.Print

