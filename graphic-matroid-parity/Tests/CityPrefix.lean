import Tests.CityProof

/-!
# The same answer for every larger output log

An old pair keeps exactly the same witness, with the actual
intermediate pin names or the very same small-graph address.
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

def tickets (a : Station) (L : List Signal) := (collect a L).1.2.1
def batch (a : Station) (L : List Signal) := (collect a L).1.2.2
def Shows (a : Station) (L : List Signal) (u v : Signal) :=
  Witnessed (tickets a L) (batch a L) u.pin v.pin

variable {L R : List Signal} {w : Witness}

theorem extend_once (g : a.Valid) (h : Legal a L) (r : Flight.legal a.N u.2)
    (e : u.time = L.length+1) (n : ∀ v ∈ L, v.pin ≠ u.pin) :
    (tickets a L).toList <+: (tickets a (L++[u])).toList ∧
    (batch a L).toList <+: (batch a (L++[u])).toList := by
  obtain ⟨_,_,_,_,k⟩ := all g h
  obtain ⟨_,_,_,_,k',_⟩ := next k r e n
  unfold tickets batch
  rw [k.calls.value,k'.calls.value]
  simp only [Station.scene,Array.toList_append]
  exact ⟨List.prefix_append ..,List.prefix_append ..⟩

theorem extended (g : a.Valid) (h : Legal a R) (p : L <+: R) :
    Legal a L ∧ (tickets a L).toList <+: (tickets a R).toList ∧
    (batch a L).toList <+: (batch a R).toList := by
  induction h with
  | empty =>
    obtain rfl := p.eq_of_length_le (Nat.zero_le _)
    exact ⟨.empty,List.prefix_refl _,List.prefix_refl _⟩
  | @put T u h r e n ih =>
    by_cases l : L.length ≤ T.length
    · have q : L <+: T := by
        rw [List.prefix_iff_eq_take,List.take_append_of_le_length l] at p
        exact List.prefix_iff_eq_take.mpr p
      have t := ih q
      have s := extend_once g h r e n
      exact ⟨t.1,t.2.1.trans s.1,t.2.2.trans s.2⟩
    obtain rfl := p.eq_of_length_le (by rw [List.length_append,List.length_singleton]; omega)
    exact ⟨.put h r e n,List.prefix_refl _,List.prefix_refl _⟩

theorem Witnessed.keep (e : x.toList <+: x'.toList) (d : y.toList <+: y'.toList)
    (t : Witnessed x y α β w) : Witnessed x' y' α β w := by
  rcases w with xs|⟨i,j⟩
  · unfold Witnessed at *
    induction t with
    | one h => exact .one (d.subset h)
    | step _ h ih => exact .step ih (d.subset h)
  obtain ⟨u,m,v,n,h⟩ := t
  have q : line i j x.toList <+: line i j x'.toList := e.filter _
  exact ⟨u,q.subset m,v,q.subset n,h⟩

theorem stable (g : a.Valid) (h : Legal a R) (p : L <+: R)
    (s : u ∈ L) (t : v ∈ L) (e : u.2.1 = true) (f : v.2.1 = false) :
    Shows a R u v w ↔ Shows a L u v w := by
  obtain ⟨l,r,b⟩ := extended g h p
  have keep : ∀ {w}, Shows a L u v w → Shows a R u v w :=
    fun y => Witnessed.keep r b y
  have old := (measured g l).2.2.2 u s v t e f
  have new := (measured g h).2.2.2 u (p.subset s) v (p.subset t) e f
  refine ⟨?_,keep⟩
  intro a'
  have hit : Hits a u v := by
    by_contra d
    exact new.2 d w a'
  obtain ⟨m,q,_⟩ := old.1.mp hit
  have c : w = m := (new.1.mp hit).unique a' (keep q)
  exact c.symm ▸ q

end Sequence
end GMP.Search.City
