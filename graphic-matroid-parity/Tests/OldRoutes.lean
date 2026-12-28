import GMP.Time.Search.HubSort

/-!
# Stability of all routes between old addresses

The directed graph in Section 13 may store duplicate records for an arc.
Track the ordered edge list of each path in the underlying directed graph.
The full set of these lists for two old endpoints remains unchanged
when registering a terminal and splitting its regions, in either orientation.
-/

namespace GMP.Search.Street

namespace System

/-- Successive edges, with the direction retained. -/
inductive Route (D : System) : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | stop (i) : Route D i i []
  | next {i j k es} : D.link i j → Route D j k es → Route D i k ((i,j) :: es)

variable {D A : System} {i j k c : ℕ} {L : Links} {es fs : List (ℕ × ℕ)}

theorem Route.chain (p : D.Route i j es) : D.reaches i j := by
  induction p with
  | stop => exact .refl
  | next h _ ih => exact ih.head h

theorem Route.extend (p : D.Route i j es) (e : D.link j k) :
    D.Route i k (es ++ [(j,k)]) := by
  induction p with
  | stop => exact .next e (.stop _)
  | next h _ ih => exact .next h (ih e)

theorem routes_iff : D.reaches i j ↔ ∃ es, D.Route i j es := by
  constructor
  · intro p
    induction p with
    | refl => exact ⟨[],.stop _⟩
    | tail _ h ih =>
      obtain ⟨es,t⟩ := ih
      exact ⟨_,t.extend h⟩
  · rintro ⟨_,p⟩
    exact p.chain

theorem Route.keep (p : D.Route i j es) (g : D.Grows A c L) : A.Route i j es := by
  induction p with
  | stop => exact .stop _
  | next h _ ih => exact .next ((g.links _ _).mpr (.inl h)) ih

/-- Every edge of the route was already present. Even a fresh record of an old
arc on such a route is excluded by the birth condition. -/
theorem Route.earlier (g : D.Grows A c L) (p : A.Route i k es) (u : D.on i) (v : D.on k) :
    D.Route i k es ∧ ∀ e ∈ es, ¬L e.1 e.2 := by
  induction p with
  | stop => exact ⟨.stop _,by simp⟩
  | @next i j k es h tail ih =>
    have m := Hub.isolate g h tail.chain v u
    have old : ¬L i j := fun t => (g.date t).elim (Hub.yesterday g u).ne (Hub.yesterday g m).ne
    obtain ⟨r,hist⟩ := ih m v
    refine ⟨.next (((g.links i j).mp h).resolve_right old) r,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl|mem
    · exact old
    exact hist e mem

theorem Grows.route_iff (g : D.Grows A c L) (u : D.on i) (v : D.on j) :
    A.Route i j es ↔ D.Route i j es :=
  ⟨fun p => (p.earlier g u v).1,fun p => p.keep g⟩

/-- Any finite number of further registrations. -/
def Later := _root_.Relation.ReflTransGen (fun D A : System => ∃ c L, D.Grows A c L)

theorem Later.stable (h : Later D A) (u : D.on i) (v : D.on j) :
    A.on i ∧ A.on j ∧ ∀ es, A.Route i j es ↔ D.Route i j es := by
  induction h with
  | refl => exact ⟨u,v,fun _ => Iff.rfl⟩
  | tail _ t ih =>
    obtain ⟨c,L,g⟩ := t
    obtain ⟨x,y,r⟩ := ih
    exact ⟨(g.old x).1,(g.old y).1,fun es => (g.route_iff x y).trans (r es)⟩

theorem Later.reaches_iff (h : Later D A) (u : D.on i) (v : D.on j) :
    A.reaches i j ↔ D.reaches i j := by
  rw [routes_iff,routes_iff]
  exact exists_congr (h.stable u v).2.2

theorem Later.unique (h : Later D A) (u : D.on i) (v : D.on j)
    (one : ∀ p q, D.Route i j p → D.Route i j q → p = q)
    (p : A.Route i j es) (q : A.Route i j fs) : es = fs :=
  one es fs (((h.stable u v).2.2 _).mp p) (((h.stable u v).2.2 _).mp q)

end System

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire City Indexing

variable {a : Station} {Z Z' : State} {b : ℕ} {u x y : Signal} {lives : Signal → Prop}
  {X X' : Locker.Tickets} {Y Y' : Batch}

/-- Apply the result to the actual insertion certificate used by the search.
The two old terminals can be on either side. -/
theorem old_terminals (e : Entry a u Z X Y Z' X' Y') (w : Roster a Z lives)
    (w' : Roster a Z' (post lives u)) (d : Dated a Z u.time) (z : Radius a lives b)
    (z' : Radius a (post lives u) b) (r : Bool) (p : lives x) (q : lives y)
    (es : List (ℕ × ℕ)) :
    (model b r a Z' (post lives u)).Route (pole b x) (pole b y) es ↔
    (model b r a Z lives).Route (pole b x) (pole b y) es := by
  obtain ⟨_,_,g⟩ := grows e w w' d z z' r
  exact g.route_iff (pole_on w z p r).1 (pole_on w z q r).1

end GMP.Search.Street
