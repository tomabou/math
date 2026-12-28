import Tests.CityPlace
import Tests.CityPaths

/-!
# The physical contact has one realisation

The left summand is the list of intermediate vertices of a
nonempty walk in the global directed graph. The right summand
names the site and row of a small bipartite graph. Both alternatives
refer to the same registration history.
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket} {Z Z' : State} {lives : Signal → Prop}
  {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

abbrev Witness := List Pin ⊕ (ℕ × ℕ)

def Realizes (a : Station) (Z : State) (u v : Signal) : Witness → Prop
  | .inl xs => Steps (Arcs a Z) u.pin xs v.pin
  | .inr (i,j) => a.visits u i ∧ a.visits v i ∧
      AtRow (Z.office i).z (a.signal i u) (a.signal i v) j

def readLocation (w : Location) : Witness :=
  match w.2 with
  | .inl xs => .inl xs
  | .inr j => .inr (w.1,j)

namespace Roster

variable (s : Roster a Z lives) (k : Separated a Z) (p₁ : lives u) (p₂ : lives v)
    (e : u.2.1 = true) (f : v.2.1 = false)
include s p₁ p₂ e f

theorem realization {w : Witness} :
    Realizes a Z u v w ↔ ∃ x, Located a Z u v x ∧ readLocation x = w := by
  constructor
  · rcases w with xs|⟨i,j⟩
    · intro h
      obtain ⟨i,m,n,t⟩ := (s.steps_iff p₁ p₂ e f).mp h
      exact ⟨(i,.inl xs),⟨m,n,t⟩,rfl⟩
    exact fun h => ⟨(i,.inr j),h,rfl⟩
  rintro ⟨⟨i,xs|j⟩,h,rfl⟩
  · exact (s.steps_iff p₁ p₂ e f).mpr ⟨i,h⟩
  exact h

include k

theorem unique_witness {x y : Witness}
    (m : Realizes a Z u v x) (n : Realizes a Z u v y) : x = y := by
  obtain ⟨j,t,rfl⟩ := (s.realization p₁ p₂ e f).mp m
  obtain ⟨i,b,rfl⟩ := (s.realization p₁ p₂ e f).mp n
  exact congrArg _ (s.same_place k p₁ p₂ e f t b)

/-- In particular a walk, if it exists, is unique, not just
unique among walks chosen by a propagation rule. -/
theorem unique_path {xs ys : List Pin}
    (m : Steps (Arcs a Z) u.pin xs v.pin) (n : Steps (Arcs a Z) u.pin ys v.pin) :
    xs = ys :=
  Sum.inl.inj (s.unique_witness k p₁ p₂ e f (x:=.inl xs) (y:=.inl ys) m n)

theorem alternative : Hits a u v ↔ ∃! x, Realizes a Z u v x := by
  rw [s.locate_iff k p₁ p₂ e f]
  constructor
  · rintro ⟨w,m⟩
    have x := (s.realization p₁ p₂ e f (w:=readLocation w)).mpr ⟨_,m,rfl⟩
    exact ⟨_,x,fun _ y => s.unique_witness k p₁ p₂ e f y x⟩
  rintro ⟨_,y,_⟩
  obtain ⟨w,m,_⟩ := (s.realization p₁ p₂ e f).mp y
  exact ⟨_,m⟩

end Roster
end GMP.Search.City
