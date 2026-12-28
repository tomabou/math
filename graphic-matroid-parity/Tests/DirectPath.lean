import Tests.WireRoutes
import GMP.Time.Search.DepotExpansion

/-!
# Paths in the actual directed relation at a site

Every internal pin is retained, in reverse order. The path definition
permits arbitrary repetitions and even an empty list of relays.
The endpoint restrictions and static links follow from the emitted arcs.
-/

namespace GMP.Search.Depot

open GMP.Search.Geometry hiding Site
open Wire Wire.Piece Wire.Locker

/-- A nonempty directed walk from `o` to the final pin, with exactly the
listed internal pins in reverse order. -/
inductive Steps (R : Relation) (o : Pin) : List Pin → Pin → Prop
  | one {v} : R o v → Steps R o [] v
  | step {u v xs} : Steps R o xs u → R u v → Steps R o (u :: xs) v

def DirectPath (z : Rack) (E : Posts) (p l : Piece) (xs : List Pin) :=
  Steps (direct z E) (.pole true p.id) xs (.pole false l.id)

variable {g : Rates} {z : Rack} {E : Posts} {p l : Piece} {u v : Pin} {xs : List Pin}

private theorem arc_cases (e : direct z E u v) :
    z.site.fixed u v ∨
    (∃ i ∈ z.history, i.src = true ∧ u = .pole true i.id ∧ E i v) ∨
    (∃ i ∈ z.history, i.src = false ∧ E i u ∧ v = .pole false i.id) := by
  rcases e with a|⟨i,m,b⟩
  · exact .inl a
  cases t : i.src with
  | true =>
    simp only [posting,t,ite_true,Print.source] at b
    exact .inr (.inl ⟨i,m,t,b⟩)
  | false =>
    simp only [posting,t,Bool.false_eq_true,ite_false,Print.sink] at b
    exact .inr (.inr ⟨i,m,t,b⟩)

private theorem not_source (h : Wired g z E) (e : direct z E u v) (k : ℕ) :
    v ≠ .pole true k := by
  rintro rfl
  rcases arc_cases e with ⟨_,_,s⟩|⟨_,m,_,_,b⟩|⟨_,_,_,_,c⟩
  · cases s
  · exact h.active m b
  · cases c

private theorem walk_not_source (h : Wired g z E) (t : Steps (direct z E) u xs v) (k : ℕ) :
    v ≠ .pole true k := by
  cases t with
  | one e => exact not_source h e k
  | step _ e => exact not_source h e k

private theorem enter_pin (h : Wired g z E)
    (ids : ∀ i ∈ z.history, ∀ j ∈ z.history, i.src = j.src → i.id = j.id → i = j)
    (hp : p ∈ z.history) (sp : p.src = true) (e : direct z E (.pole true p.id) v) :
    E p v := by
  rcases arc_cases e with ⟨_,_,s⟩|⟨i,m,t,b,d⟩|⟨_,m,_,d,_⟩
  · cases s
  · have r := ids p hp i m (sp.trans t.symm) (Pin.pole.inj b).2
    exact r.symm ▸ d
  · exact (show False from h.active m d).elim

private theorem leave_pin (h : Wired g z E)
    (ids : ∀ i ∈ z.history, ∀ j ∈ z.history, i.src = j.src → i.id = j.id → i = j)
    (hl : l ∈ z.history) (sl : l.src = false) (e : direct z E u (.pole false l.id)) :
    E l u := by
  rcases arc_cases e with ⟨_,_,s⟩|⟨_,m,_,_,d⟩|⟨i,m,t,d,b⟩
  · cases s
  · exact (show False from h.active m d).elim
  · have r := ids l hl i m (sl.trans t.symm) (Pin.pole.inj b).2
    exact r.symm ▸ d

private theorem to_route (h : Wired g z E)
    (ids : ∀ i ∈ z.history, ∀ j ∈ z.history, i.src = j.src → i.id = j.id → i = j)
    (hp : p ∈ z.history) (sp : p.src = true)
    (t : Steps (direct z E) (.pole true p.id) xs v) (endOk : ∀ i, v ≠ .pole false i) :
    Site.Simple.Route z.site (E p) v (v :: xs) := by
  induction t with
  | one e => exact .start (enter_pin h ids hp sp e)
  | @step u v xs q e ih =>
    rcases arc_cases e with ⟨i,m,s⟩|⟨_,_,_,b,_⟩|⟨_,_,_,_,b⟩
    · refine .step (ih ?_) ⟨i,m,s⟩
      rintro j rfl
      cases s
    · exact (walk_not_source h q _ b).elim
    · exact (endOk _ b).elim

private theorem of_route (hp : p ∈ z.history) (sp : p.src = true)
    (t : Site.Simple.Route z.site (E p) v xs) :
    ∃ ys, xs = v :: ys ∧ Steps (direct z E) (.pole true p.id) ys v := by
  induction t with
  | start e =>
    refine ⟨[],rfl,.one (.inr ⟨p,hp,?_⟩)⟩
    simp only [posting,sp,ite_true]
    exact ⟨rfl,e⟩
  | step _ e ih =>
    obtain ⟨ys,rfl,q⟩ := ih
    exact ⟨_,rfl,.step q (.inl e)⟩

/-- The two representations agree on every relay list, preserving
multiplicity and order. Terminal names only need to be unique per side. -/
theorem Wired.direct_iff (h : Wired g z E)
    (ids : ∀ i ∈ z.history, ∀ j ∈ z.history, i.src = j.src → i.id = j.id → i = j)
    (hp : p ∈ z.history) (hl : l ∈ z.history) (sp : p.src = true) (sl : l.src = false)
    {xs : List Pin} :
    DirectPath z E p l xs ↔ Site.Simple.Via z.site (E p) (E l) xs := by
  constructor
  · intro t
    cases t with
    | one e => exact (show False from h.active hl (leave_pin h ids hl sl e)).elim
    | @step u _ ys q e =>
      have b := leave_pin h ids hl sl e
      refine ⟨u,b,to_route h ids hp sp q ?_⟩
      rintro i rfl
      exact h.active hl b
  · rintro ⟨v,b,t⟩
    obtain ⟨ys,rfl,q⟩ := of_route hp sp t
    refine .step q (.inr ⟨l,hl,?_⟩)
    simp only [posting,sl,Bool.false_eq_true,ite_false]
    exact ⟨b,rfl⟩

end GMP.Search.Depot
