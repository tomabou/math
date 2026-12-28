import GMP.Queries.Epoch.Operate
import GMP.Queries.Epoch.Transitions

/-!
# The old view, the cuts, and the new view
-/

namespace GMP.Queries.Epoch

open GMP.Cost Stack Keys.Index Net
open Anchor (Item Guide Tuple)
open Keys (Bit)

variable {R Z Y W : Type} {q : Quote} {l : Layout}
  {f : Program (Item R) Z} {L : Protocol W (Item R) Z}
  {B T U : ℕ} {v : Stage R Z Y q} {g : W → Guide R q.d}
  {u u' : W} {z z' : Z} {P : Item R → Prop} {r : Item R → Bit}
  {s : Supports f L (l.E.capacity q.a) l.E.h B l.A T U}

theorem Ready.advance (a : Ready v L l g) (dim : Fits q l s.ledger B T)
    (h : L.next u u' z z' P) :
    Advances (v.extend f).device (v.place l s g u) (v.place l s g u') z z' P
      (((q.design l (f.price l.E.h)).layer s.ledger).step (L.date u)) := by
  let d := q.design l (f.price l.E.h)
  obtain ⟨day,old,fresh⟩ := L.after h
  obtain ⟨flag,test,move,tick⟩ := a.edge h
  change Advances _ _ _ _ _ _ (d.move s.ledger (L.date u))
  by_cases e : l.W ∣ L.date u+1
  · rw [Design.move,ite_eq_left (show d.width ∣ L.date u+1 from e)]
    rw [decide_eq_true e] at flag
    have r := reset (D := v.code) (E := l.E) (g := g u) (g' := g u')
      (k := d.terms s.ledger (L.date u)) (k' := d.terms s.ledger (L.date u'))
      (r := q.rate l.E.h) (a.runs dim old) (a.runs dim fresh)
      (by rwa [day]) (s.dormant u u') flag test move tick
    rw [s.bill,s.bill] at r
    rw [← day]
    exact r
  · rw [Design.move,ite_eq_right (show ¬ d.width ∣ L.date u+1 from e)]
    rw [decide_eq_false e] at flag
    apply stay (D := v.code) (E := l.E)
      (k := d.terms s.ledger (L.date u)) (k' := d.terms s.ledger (L.date u'))
      v.verified.works a.pos (s.runs old) (s.size u) flag test (a.pass h e) _ rfl _
      (s.advance h)
    · rw [s.bill]
      exact s.compact.debit dim (L.date u)
    · rw [day]
      exact (s.compact.toRegular.spend (D := d) dim.nested e).le

def Ready.extend (a : Ready v L l g) (s : Supports f L (l.E.capacity q.a) l.E.h B l.A T U)
    (dim : Fits q l s.ledger B T) :
    Supports (v.extend f) L l.E.M l.E.h B l.A T l.W :=
  ⟨(q.design l (f.price l.E.h)).layer s.ledger,v.place l s g,s.compact.layer dim,rfl,
    fun _ => rfl,fun u u' => same_dormant (s.dormant u u'),v.price l s g,
    a.runs dim,fun h => a.ask h s,a.advance dim⟩

end GMP.Queries.Epoch
