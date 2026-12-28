import GMP.Time.Search.Peek

/-!
# Typed interpretation of a calendar visit

Restoring a normalized suffix retains the current event. This is
needed when a hit stops the scan before any mutation is performed.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change

variable {K Z X : Type} [LinearOrder K] {P : Dock K Z X} {D : Channel K}
  {n m k budget : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {A : Layout K n m} {I : Station Z → Prop} {R : Station Z → ℕ}
  {q : Station Z} {key : K}

namespace Policy

variable (h : Policy P G s k A I R budget) (d : Matches D G s k A)
include h d

theorem agrees (a : I q) (inv : A.inv (q.view G s)) (v : K) :
    (D.test ((P.opened q).1.1.1.1,v)).1 = true ↔ A.live (q.view G s) v := by
  obtain ⟨date,f,ok⟩ := h.valid a
  have clock : q.1 = (k,q.core) := Prod.ext date rfl
  rw [(h.front a inv).1,clock]
  exact d.test ok _

theorem buffer (a : I q) (inv : A.inv (q.view G s)) :
    Buffer A (q.view G s) (Dock.test D) D.blank (P.drain q).1 := by
  have front := (h.front a inv).2.1
  refine ⟨front.size,front.order,?_⟩
  intro i z _ pos
  change (P.opened q).1.1.2[i]? = some z at pos
  change (D.test ((P.opened q).1.1.1.1,((P.opened q).1.1.2[i]?).getD D.blank)).1 = true ↔ _
  rw [pos]
  exact h.agrees d a inv _

theorem fetch (a : I q) (inv : A.inv (q.view G s)) :
    let z := (P.device D).fetch q
    z.1.1 = (P.closed q).1 ∧
      (if z.1.2.1 then some z.1.2.2 else none) = (P.opened q).1.1.2[(P.opened q).1.2]? ∧
      z.2 ≤ (P.opened q).2 + (P.closed q).2 + 256 := by
  have front := (h.front a inv).2.1
  exact P.fetch D front.size fun x eq => (h.agrees d a inv x).mpr (front.live eq)

theorem pick (a : I q) (inv : A.inv (q.view G s))
    (events : Offered A (q.view G s) (P.pending q))
    (ok : ((P.device D).fetch q).1.2.1 = true) :
    A.First (q.view G s) ((P.device D).fetch q).1.2.2 := by
  have first := (h.buffer d a inv).stops d.law inv events
  have e : selected (Dock.test D) D.blank (P.drain q).1 = some ((P.device D).fetch q).1.2.2 := by
    have m := (P.device D).fetch_key q
    rw [ok,ite_eq_left rfl] at m
    exact m.symm
  rw [e] at first
  exact first

end Policy
end GMP.Search.Schedule
