import Tests.CityHistory

/-!
# The two output logs determine all witnesses

The test reads only the two terminal names, the lists of output
records and the proposed path or row. The small-graph test uses
the sampled data and the inherited bits actually written in the tickets.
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

namespace Sequence

def label (b : Ticket) : Pin := .pole b.2.1.2.1 b.2.1.1

def Row (x : Tickets) (α β : Pin) (i j : ℕ) :=
  ∃ s ∈ line i j x.toList, ∃ t ∈ line i j x.toList,
    label s = α ∧ label t = β ∧ Mini.edge s.2.2 t.2.2

def Witnessed (x : Tickets) (y : Batch) (α β : Pin) : Witness → Prop
  | .inl xs => Steps (fun p q => arrow p q ∈ y.toList) α xs β
  | .inr (i,j) => Row x α β i j

variable {L : List Signal} {cost : ℕ}
namespace Certified
variable (h : Certified a L Z x y cost)
include h

theorem ticket {t : Ticket} (s : u ∈ L)
    (b : t ∈ line i j x.toList) (e : label t = u.pin) :
    a.visits u i ∧ a.signal i u ∈ archive (Z.office i).z j ∧
      t = note (Z.office i).z.site j (a.signal i u) := by
  rw [h.printed] at b
  by_cases k : i ≤ a.K
  · rw [ite_eq_left k,cards,List.mem_map] at b
    obtain ⟨p,n,rfl⟩ := b
    obtain ⟨v,m,r,f⟩ := (h.roster.listed i k p).mp (archived.mp n).1
    subst p
    have eq : v = u := h.roster.keys m s e
    subst v
    exact ⟨r,n,rfl⟩
  rw [ite_eq_right k] at b
  contradiction

theorem row_iff (s : u ∈ L) (t : v ∈ L) :
    Row x u.pin v.pin i j ↔ Realizes a Z u v (.inr (i,j)) := by
  have edge (m : a.visits u i) :
      Mini.edge (Piece.copy (Z.office i).z.site j (a.signal i u))
        (Piece.copy (Z.office i).z.site j (a.signal i v)) ↔
        Piece.edge (Z.office i).z.site j (a.signal i u) (a.signal i v) := by
    have k := h.roster.stable.good _ (h.roster.env.bound m)
    apply (k.wired.valid _ (h.roster.piece s m)).edge
    rw [Site.base,k.film]
    exact h.roster.env.base
  constructor
  · rintro ⟨l,o,r,p,c,d,e⟩
    obtain ⟨m,w,rfl⟩ := h.ticket s o c
    obtain ⟨n,f,rfl⟩ := h.ticket t p d
    exact ⟨m,n,w,f,(edge m).mp e⟩
  rintro ⟨m,n,w,f,e⟩
  unfold Row
  rw [h.printed,ite_eq_left (h.roster.env.bound m),cards]
  exact ⟨_,List.mem_map_of_mem w,_,List.mem_map_of_mem f,rfl,rfl,(edge m).mpr e⟩

theorem witness_iff (s : u ∈ L) (t : v ∈ L) (w : Witness) :
    Witnessed x y u.pin v.pin w ↔ Realizes a Z u v w := by
  rcases w with xs|⟨i,j⟩
  · have e : (fun p q => arrow p q ∈ y.toList) = Arcs a Z :=
      funext fun _ => funext fun _ => propext h.arcs.mem
    rw [Witnessed,e]
    rfl
  exact h.row_iff s t

end Certified

end Sequence
end GMP.Search.City
