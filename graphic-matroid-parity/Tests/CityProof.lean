import Tests.CityRecords

/-!
# An alternative read directly from the measured outputs

`collect` sums the charges of the given sequence of calls. It is
an observation of these calls, not an additional scheduling program.
In particular it does not choose any search events or relays.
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

def collect (a : Station) (L : List Signal) : Scene × ℕ :=
  let z := startup a.seed
  L.foldl (fun (s : Scene × ℕ) u =>
    let t := arrive ((a.settings,u),s.1.1,#[],#[])
    ((t.1.1,s.1.2.1++t.1.2.1,s.1.2.2++t.1.2.2),s.2+t.2)) ((z.1.1,#[],z.1.2),z.2)

theorem Calls.value (h : Calls a L Z x y cost) :
    collect a L = (a.scene Z.store x y,cost) := by
  induction h with
  | first e =>
    rw [collect,e]
    rfl
  | @put L Z Z' x x' y y' u cost d h e ih =>
    rw [collect,List.foldl_append]
    unfold collect at ih
    rw [ih]
    let t := arrive (a.request u Z #[] #[])
    change ((t.1.1,x++t.1.2.1,y++t.1.2.2),cost+t.2) = _
    unfold t
    rw [e]
    rfl

theorem Certified.contacts (h : Certified a L Z x y cost)
    (s : u ∈ L) (t : v ∈ L) (e : u.2.1 = true) (f : v.2.1 = false) :
    Hits a u v ↔ ∃! w, Witnessed x y u.pin v.pin w := by
  have b : Witnessed x y u.pin v.pin = Realizes a Z u v :=
    funext fun w => propext (h.witness_iff s t w)
  rw [b]
  exact h.roster.alternative h.separated s t e f

theorem Certified.none (h : Certified a L Z x y cost)
    (s : u ∈ L) (t : v ∈ L) (e : u.2.1 = true) (f : v.2.1 = false)
    (m : ¬Hits a u v) (w : Witness) :
    ¬Witnessed x y u.pin v.pin w := by
  intro p
  have q := (h.witness_iff s t w).mp p
  obtain ⟨i,b,_⟩ := (h.roster.realization s t e f).mp q
  exact m ((h.roster.locate_iff h.separated s t e f).mpr ⟨i,b⟩)

/-- An arbitrary legal sequence of registration calls. The existential
part gives the charged states. The contact test on the right uses only
the actual output logs. Each duplicate record occupies a slot. -/
theorem measured (g : a.Valid) (h : Legal a L) :
    let out := collect a L
    let x := out.1.2.1
    let y := out.1.2.2
    (∃ Z, Z.store = out.1.1.2.2 ∧ Certified a L Z x y out.2) ∧
    x.size ≤ L.length * (4*a.steps*700000) ∧
    out.2 + x.size + y.size ≤ a.startFee + L.length * a.price ∧
    ∀ u ∈ L, ∀ v ∈ L, u.2.1 = true → v.2.1 = false →
      (Hits a u v ↔ ∃! w, Witnessed x y u.pin v.pin w) ∧
      (¬Hits a u v → ∀ w, ¬Witnessed x y u.pin v.pin w) := by
  obtain ⟨Z,x,y,d,c⟩ := all g h
  rw [c.calls.value]
  refine ⟨⟨Z,rfl,c⟩,(Nat.le_add_left _ _).trans c.count,?_,fun _ s _ t e f =>
    ⟨c.contacts s t e f,c.none s t e f⟩⟩
  change d+x.size+y.size ≤ _
  have q := c.charge
  unfold bill at q
  omega

end Sequence
end GMP.Search.City
