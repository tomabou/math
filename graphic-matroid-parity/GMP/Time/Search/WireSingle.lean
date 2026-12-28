import GMP.Time.Search.WireOptions

/-!
# Singleton arc assertions and contact orientation
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store}

structure Sends (e : Lane) (R : Relation) : Prop where
  legal : e ≠ skip → ∃ u v, e = arrow u v ∧ R u v
  all : ∀ ⦃u v⦄, R u v → e = arrow u v

def source (x : ℕ) (E : Pin → Prop) : Relation :=
  fun u v => u = .pole true x ∧ E v

def sink (x : ℕ) (E : Pin → Prop) : Relation :=
  fun u v => E u ∧ v = .pole false x

namespace Sends

variable {e : Lane} {P Q : Relation}

theorem mute (z : ∀ u v, ¬P u v) : Sends skip P :=
  ⟨fun h => (h rfl).elim,fun _ _ h => (z _ _ h).elim⟩

theorem arc (u v : Pin) (t : ∀ i j, P i j ↔ i = u ∧ j = v) : Sends (arrow u v) P := by
  refine ⟨fun _ => ⟨_,_,rfl,(t _ _).mpr ⟨rfl,rfl⟩⟩,?_⟩
  intro i j x
  obtain ⟨rfl,rfl⟩ := (t i j).mp x
  rfl

theorem change (s : Sends e P) (t : ∀ i j, Q i j ↔ P i j) : Sends e Q :=
  (show Q = P from funext fun i => funext fun j => propext (t i j)).symm ▸ s

theorem single (s : Sends e P) (x : Batch) : Added x (x.push e) P := by
  refine ⟨[e],by simp,?_,?_⟩
  · rintro y h
    rw [List.mem_singleton.mp h]
    exact s.legal
  intro u v t
  exact List.mem_singleton.mpr (s.all t).symm

theorem forbid (s : Sends e P) (b : Bool) :
    Sends (if b then e else skip) (fun i j => b = true ∧ P i j) := by
  cases b with
  | false => exact mute (by simp)
  | true => exact s.change (by simp)

end Sends

abbrev Sink := ℕ × Pattern × Ink × Four

def letter (a : Site) (x : ℕ) (y : Pattern) (q : Ink) : Sink :=
  (x,y,q,marks a.board q)

def deliver (z : Raw × ℕ) :=
  Cost.bind (post (false,z.2)) fun v => emit (z.1,v)

theorem deliver_expr : Expr Bit deliver := by certify_cost [post_expr,emit_expr]

theorem deliver_eq (u : Pin) (x : ℕ) : deliver (u.raw,x) = (arrow u (.pole false x),1) := rfl

end GMP.Search.Wire.Print

