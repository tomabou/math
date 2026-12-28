import GMP.Time.Search.WireMatch

/-!
# Every selection begins with the recipient's unique type
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {m : Canopy.Store}

theorem pairs_spec (g : Given a N K H i m) :
    pairs.Correct (request a m i) a.base 2 281 (Matches a i) := by
  refine ⟨g.positive,?_,?_,?_⟩
  · rintro j _ ⟨⟨y,k⟩,z,t⟩ _
    exact choose_price a m i j y k z t
  · rintro j _ ⟨⟨y,k⟩,z,t⟩ v
    change (a.row y ∧ a.col k) ∧ z < 32 ∧ t < 34 at v
    change (choose _).1 ≠ skip → ∃ u v, (choose _).1 = arrow u v ∧ _
    by_cases h : a.hit y k z t
    · exact fun _ => ⟨_,_,on a m i j y k z t h,.select v.1.1 v.1.2 v.2.1 v.2.2 h⟩
    exact fun n => (n (off a m i j y k z t h)).elim
  intro u v h
  cases h with
  | @select w y k z t x r b c e =>
    cases w with
    | false => exact ⟨0,by decide,((y,k),z,t),⟨⟨x,r⟩,b,c⟩,on a m i 0 y k z t e⟩
    | true => exact ⟨1,by decide,((y,k),z,t),⟨⟨x,r⟩,b,c⟩,on a m i 1 y k z t e⟩

theorem pairs_work : pairs.ix.work = 112 := rfl

theorem pairs_volume (b : ℕ) : pairs.volume b 2 = 2*((b^5*8192)*(32*34)) := by
  change 2*((firstIndex.size b).1*(32*34)) = _
  rw [firstIndex_size]

theorem pairs_price (b : ℕ) : pairs.budget b 2 281 ≤ 10000000000*(b^5+1) := by
  unfold Sheet.budget
  rw [pairs_work,pairs_volume]
  omega

end GMP.Search.Wire.Print

