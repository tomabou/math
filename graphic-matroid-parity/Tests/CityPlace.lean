import Tests.ExclusiveCity

/-!
# One responsible site and one location within it

The flight table can send each terminal to several sites. The
first-coordinate theorem chooses a single common site. In that
site the second coordinate chooses a whole path or a single row.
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

abbrev Location := ℕ × (List Pin ⊕ ℕ)

def Located (a : Station) (Z : State) (u v : Signal) (w : Location) :=
  a.visits u w.1 ∧ a.visits v w.1 ∧
    Place (Z.office w.1).z (Z.office w.1).E (a.signal w.1 u) (a.signal w.1 v) w.2

namespace Roster

variable (s : Roster a Z lives) (k : Separated a Z) (p₁ : lives u) (p₂ : lives v)
    (e : u.2.1 = true) (f : v.2.1 = false)
include s k p₁ p₂ e f

theorem local_iff (x : a.visits u i) (y : a.visits v i) :
    (∃ w, Located a Z u v (i,w)) ↔ Hits a u v ∧ Pair a u v i := by
  have h := s.env.bound x
  rw [← (s.stable.good _ h).hit s.env (s.legal p₁) (s.legal p₂) x y,
    (k _ h).recorded (s.piece p₁ x) (s.piece p₂ y) e f]
  exact ⟨fun ⟨w,_,_,m⟩ => ⟨w,m⟩,fun ⟨w,m⟩ => ⟨w,x,y,m⟩⟩

theorem locate_iff : Hits a u v ↔ ∃ w, Located a Z u v w := by
  constructor
  · intro h
    obtain ⟨i,m,_⟩ := s.env.pair (s.legal p₁) (s.legal p₂) h
    obtain ⟨w,o⟩ := (s.local_iff k p₁ p₂ e f m.1 m.2.1).mpr ⟨h,m⟩
    exact ⟨_,o⟩
  rintro ⟨⟨i,w⟩,o⟩
  exact ((s.local_iff k p₁ p₂ e f o.1 o.2.1).mp ⟨w,o⟩).1

theorem same_place {x y : Location} (v₁ : Located a Z u v x)
    (v₂ : Located a Z u v y) : x = y := by
  rcases x with ⟨i,t⟩
  rcases y with ⟨j,l⟩
  have b := (s.local_iff k p₁ p₂ e f v₁.1 v₁.2.1).mp ⟨t,v₁⟩
  have c := (s.local_iff k p₁ p₂ e f v₂.1 v₂.2.1).mp ⟨l,v₂⟩
  have eq : i = j := (s.env.pair (s.legal p₁) (s.legal p₂) b.1).unique b.2 c.2
  subst j
  have h := s.env.bound v₁.1
  have z := (k _ h).one (s.piece p₁ v₁.1) (s.piece p₂ v₁.2.1) e f v₁.2.2 v₂.2.2
  exact congrArg (Prod.mk i) z

theorem exactly_one : Hits a u v ↔ ∃! w, Located a Z u v w := by
  rw [s.locate_iff k p₁ p₂ e f]
  exact ⟨fun ⟨w,o⟩ => ⟨w,o,fun _ h => s.same_place k p₁ p₂ e f h o⟩,
    ExistsUnique.exists⟩

end Roster

end GMP.Search.City
