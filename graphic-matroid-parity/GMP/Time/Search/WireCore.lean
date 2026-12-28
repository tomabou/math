import GMP.Time.Search.WireLifts

/-!
# Verification of the first sheet
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {m : Canopy.Store}

theorem core_spec (g : Given a N K H i m) :
    core.Correct (request a m i) a.base 2 16400 (Lifts a i) := by
  refine ⟨g.positive,fun j _ t _ => (lift_eq g j t.1 t.2).2,?_,?_⟩
  · rintro j _ ⟨k,z⟩ v
    change a.col k ∧ z < 32 at v
    change (lift _).1 ≠ skip → ∃ u v, (lift _).1 = arrow u v ∧ _
    rw [(lift_eq g j k z).1]
    unfold row
    split
    · exact fun _ => ⟨_,_,rfl,.link v.1 v.2⟩
    split
    · exact fun h => (h rfl).elim
    rename_i t
    exact fun _ => ⟨_,_,rfl,.rise v.1 v.2 t⟩
  intro u v h
  cases h with
  | @link k z x t =>
    refine ⟨0,by decide,(k,z),⟨x,t⟩,?_⟩
    exact (lift_eq g 0 k z).1
  | @rise k z x t h =>
    refine ⟨1,by decide,(k,z),⟨x,t⟩,?_⟩
    exact (lift_eq g 1 k z).1.trans (ite_eq_right h)

theorem core_work : core.ix.work = 16 := rfl
theorem core_volume (b : ℕ) : core.volume b 2 = 2*(b*4*32) := rfl

theorem core_price (b : ℕ) : core.budget b 2 16400 ≤ 5000000*(b+1) := by
  unfold Sheet.budget
  rw [core_work,core_volume]
  omega

end GMP.Search.Wire.Print

