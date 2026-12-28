import Tests.CityAlternative
import Tests.CityDual

/-!
# Terminal histories, including costs and emitted records

Iterate the station's actual initialization and registration procedures.
The sum is the sum of their fixed-record costs. The two input logs are
empty at every registration. Only the observation concatenates outputs. The final
bound retains the potential and the space occupied by both output logs.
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

variable {L : List Signal} {cost : ℕ}

/-- A clock tick for each legal registration, starting at one. -/
inductive Legal (a : Station) : List Signal → Prop
  | empty : Legal a []
  | put {L : List Signal} {u : Signal} : Legal a L → Flight.legal a.N u.2 →
      u.time = L.length+1 → (∀ v ∈ L, v.pin ≠ u.pin) → Legal a (L ++ [u])

/-- Exactly one startup and then one `arrive` call per terminal. -/
inductive Calls (a : Station) : List Signal → State → Tickets → Batch → ℕ → Prop
  | first {Z : State} {y : Batch} {d : ℕ} :
      startup a.seed = ((a.assets Z.store,y),d) → Calls a [] Z #[] y d
  | put {L : List Signal} {Z Z' : State} {x x' : Tickets} {y y' : Batch} {u : Signal}
      {cost d : ℕ} : Calls a L Z x y cost →
      arrive (a.request u Z #[] #[]) = (a.scene Z'.store x' y',d) →
      Calls a (L ++ [u]) Z' (x++x') (y++y') (cost+d)

structure Certified (a : Station) (L : List Signal) (Z : State)
    (x : Tickets) (y : Batch) (cost : ℕ) : Prop where
  calls : Calls a L Z x y cost
  roster : Roster a Z (· ∈ L)
  separated : Separated a Z
  clock : Dated a Z (L.length+1)
  printed : Printed a Z x.toList
  arcs : Bundle y.toList (Arcs a Z)
  charge : cost + bill a Z x y ≤ a.startFee + L.length * a.price
  count : ticketReserve a Z + x.size ≤ L.length * (4*a.steps*700000)

theorem start (g : a.Valid) : ∃ Z y d, Certified a [] Z #[] y d := by
  obtain ⟨Z,y,d,t,h,b⟩ := startup_spec g
  refine ⟨Z,y,d,.first t,?_,h.separated,h.after,h.printed,h.arcs,?_,?_⟩
  · simpa using (h.roster g)
  · simpa [bill,h.reserve] using b
  simp [h.ticketReserve_zero]

theorem next (h : Certified a L Z x y cost) (r : Flight.legal a.N u.2)
    (e : u.time = L.length+1) (n : ∀ v ∈ L, v.pin ≠ u.pin) :
    ∃ Z' x' y' d, Certified a (L++[u]) Z' (x++x') (y++y') (cost+d) ∧
      Entry a u Z #[] #[] Z' x' y' := by
  obtain ⟨Z',x',y',d,t,g,s,l,b⟩ :=
    Separated.insert_dual h.roster.env r h.roster.stable h.separated
      (by rw [e]; exact h.clock) #[] #[]
  refine ⟨Z',x',y',d,⟨.put h.calls t,?_,s,?_,?_,?_,?_,?_⟩,g⟩
  · have eq : post (· ∈ L) u = (· ∈ L++[u]) := by
      funext v
      simp [post]
    rw [← eq]
    exact h.roster.extend g r n
  · simpa only [List.length_append,List.length_singleton,e] using g.after
  · rw [Array.toList_append]
    exact g.tickets x.toList (by simpa using h.printed)
  · obtain ⟨R,⟨l,z,a⟩,w,_⟩ := g.arcs
    simp only [List.nil_append] at z
    rw [Array.toList_append,z]
    exact h.arcs.join a w
  · rw [List.length_append,List.length_singleton,Nat.add_mul,one_mul]
    have q := h.charge
    simp only [bill,Array.size_empty,Array.size_append] at q l ⊢
    omega
  rw [List.length_append,List.length_singleton,Nat.add_mul,one_mul,Array.size_append]
  rw [Array.size_empty] at b
  have q := h.count
  omega

theorem all (g : a.Valid) (h : Legal a L) :
    ∃ Z x y d, Certified a L Z x y d := by
  induction h with
  | empty =>
    obtain ⟨Z,y,d,w⟩ := start g
    exact ⟨Z,_,y,d,w⟩
  | put _ r e n ih =>
    obtain ⟨_,_,_,_,c⟩ := ih
    obtain ⟨_,_,_,_,w,_⟩ := next c r e n
    exact ⟨_,_,_,_,w⟩

end Sequence

end GMP.Search.City
