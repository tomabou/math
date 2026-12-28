import GMP.Panels.Controller
import GMP.Panels.Confined

/-!
# Value and charge of one comparison

The potential can account for changes of representation inside a lookup.
The five input states below are exactly those produced by the five calls.
-/

namespace GMP.Panels.Dispatch

open GMP.Cost

variable {R S : Type} {q : Routine Bit (S × Request) (S × Reply)}
  {keys : Keys} {L : Lookup R} {rep : S → Prop}

/-- A local charge on the actual scalar search program, inclusive of a
change in the data structure's potential. -/
def Paid (q : Routine Bit (S × Request) (S × Reply)) (keys : Keys) (rep : S → Prop)
    (bank : S → ℕ) (cost : ℕ) : Prop :=
  ∀ s, rep s → ∀ j, j ≤ 2 → ∀ ban : Bool × ℕ,
    let z := q.run (s,keys,j,ban)
    z.2 + bank z.1.1 ≤ bank s + cost

/-- A complete call, including the assignments of the five results and
the checked scalar decision. -/
theorem comparator_eq (q : Routine Bit (S × Request) (S × Reply)) (s : S) (k : Keys) :
    let a := q.run (s,k,0,free)
    let b := q.run (a.1.1,k,1,free)
    let e := q.run (b.1.1,k,2,free)
    let u := q.run (e.1.1,k,0,exclude a.1.2)
    let v := q.run (u.1.1,k,1,exclude a.1.2)
    let z := decideRows a.1.2 b.1.2 e.1.2 u.1.2 v.1.2
    (comparator q).run (s,k) =
      ((v.1.1,z.1),a.2 + (b.2 + (e.2 + (u.2 + (v.2 + (z.2+0+1) + 1) + 1) + 1) + 1) + 1) := by
  rfl

theorem SearchSpec.compare (h : SearchSpec q keys L rep) (s : S) (hs : rep s) :
    let z := (comparator q).run (s,keys)
    rep z.1.1 ∧ L.Sound z.1.2 := by
  have a := h.correct s hs 0 (by decide) free
  have b := h.correct _ a.1 1 (by decide) free
  have e := h.correct _ b.1 2 (by decide) free
  let ban := exclude (q.run (s,keys,0,free)).1.2
  have u := h.correct _ e.1 0 (by decide) ban
  have v := h.correct _ u.1 1 (by decide) ban
  exact ⟨v.1,Lookup.verified_sound a.2 b.2 e.2 u.2 v.2⟩

theorem SearchSpec.cost (h : SearchSpec q keys L rep) {bank : S → ℕ} {cost : ℕ}
    (bound : Paid q keys rep bank cost) (s : S) (hs : rep s) :
    let z := (comparator q).run (s,keys)
    z.2 + bank z.1.1 ≤ bank s + 5*cost + 24 := by
  let a := q.run (s,keys,0,free)
  let b := q.run (a.1.1,keys,1,free)
  let e := q.run (b.1.1,keys,2,free)
  let u := q.run (e.1.1,keys,0,exclude a.1.2)
  let v := q.run (u.1.1,keys,1,exclude a.1.2)
  have ha : rep a.1.1 := (h.correct _ hs 0 (by decide) _).1
  have hb : rep b.1.1 := (h.correct _ ha 1 (by decide) _).1
  have he : rep e.1.1 := (h.correct _ hb 2 (by decide) _).1
  have hu : rep u.1.1 := (h.correct _ he 0 (by decide) _).1
  have ca : a.2 + bank a.1.1 ≤ bank s + cost := bound _ hs 0 (by decide) free
  have cb : b.2 + bank b.1.1 ≤ bank a.1.1 + cost := bound _ ha 1 (by decide) free
  have ce : e.2 + bank e.1.1 ≤ bank b.1.1 + cost := bound _ hb 2 (by decide) free
  have cu : u.2 + bank u.1.1 ≤ bank e.1.1 + cost := bound _ he 0 (by decide) (exclude a.1.2)
  have cv : v.2 + bank v.1.1 ≤ bank u.1.1 + cost := bound _ hu 1 (by decide) (exclude a.1.2)
  have final := decide_cost a.1.2 b.1.2 e.1.2 u.1.2 v.1.2
  let z := decideRows a.1.2 b.1.2 e.1.2 u.1.2 v.1.2
  change a.2 + (b.2 + (e.2 + (u.2 + (v.2 + (z.2+0+1) + 1) + 1) + 1) + 1) + 1 +
    bank v.1.1 ≤ _
  change z.2 ≤ 18 at final
  omega

end GMP.Panels.Dispatch
