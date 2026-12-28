import Tests.ExclusiveCity
import GMP.Time.Search.SupplyArrival

/-!
# The second credit is determined by the actual stored rows

Two proof states for the same output need not have identical logical
histories. The ticket reserve only uses their common directory.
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

theorem Stable.same_tickets (h : Stable a Z) (k : Stable a Z') (e : Z.store = Z'.store) :
    ticketReserve a Z = ticketReserve a Z' := by
  apply Finset.sum_congr rfl
  intro i w
  have m : i ≤ a.K := Nat.le_of_lt_succ (Finset.mem_range.mp w)
  have r := h.data i m
  rw [e,k.data i m] at r
  have q : (Z'.office i).z.rows = (Z.office i).z.rows :=
    congrArg Prod.snd (Option.some.inj r)
  unfold tokensDue
  rw [q]

theorem Separated.insert_dual (g : a.Valid) (h : Flight.legal a.N u.2) (m : Stable a Z)
    (s : Separated a Z) (e : Dated a Z u.time) (x : Tickets) (y : Batch) :
    ∃ Z' x' y' d, arrive (a.request u Z x y) =
      (a.scene Z'.store x' y',d) ∧ Entry a u Z x y Z' x' y' ∧ Separated a Z' ∧
      d+bill a Z' x' y' ≤ bill a Z x y+a.price ∧
      ticketReserve a Z' + x'.size ≤ ticketReserve a Z+x.size+4*a.steps*700000 := by
  obtain ⟨B,X,Y,D,t,q,p,r⟩ := s.insert g h m e x y
  obtain ⟨C,X',Y',D',t',q',_,k⟩ := arrive_dual g h m e x y
  have u' := Prod.mk.inj (t.symm.trans t')
  have eq : B.store = C.store := congrArg (fun z : Scene => z.1.2.2) u'.1
  have ex : X = X' := congrArg (fun z : Scene => z.2.1) u'.1
  exact ⟨B,X,Y,D,t,q,p,r,by rwa [q.stable.same_tickets q'.stable eq,ex]⟩

end GMP.Search.City
