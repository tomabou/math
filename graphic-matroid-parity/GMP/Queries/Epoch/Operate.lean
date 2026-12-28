import GMP.Queries.Epoch.Extend

/-!
# Correctness of the composite response and snapshot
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

theorem Stage.price (v : Stage R Z Y q) (l : Layout)
    (s : Supports f L (l.E.capacity q.a) l.E.h B l.A T U) (g : W → Guide R q.d) (u : W) :
    (v.place l s g u).cost = ((q.design l (f.price l.E.h)).layer s.ledger).bill (L.date u) := by
  simp only [place,Stack.status,s.bill]
  rfl

theorem Ready.runs (a : Ready v L l g) (dim : Fits q l s.ledger B T)
    (h : L.active u z P) :
    Usable (v.extend f).device (v.place l s g u) z P (l.W ∣ L.date u) := by
  let d := q.design l (f.price l.E.h)
  refine (s.runs h).attach (D := v.code) (k := d.terms s.ledger (L.date u))
    v.verified.works (s.size u) ?_ ?_ a.pos (a.header h) (a.init h) (a.scans u)
  · rw [s.bill]
    exact s.compact.toRegular.funded (D := d) dim.nested _
  · intro e
    rw [← s.width]
    exact dim.nested.divides.trans e

theorem Ready.ask (a : Ready v L l g) (h : L.query u z P r)
    (s : Supports f L (l.E.capacity q.a) l.E.h B l.A T U) :
    ((v.extend f).encode z).1.1 = z ∧ ((v.extend f).encode z).2 ≤ (v.extend f).price l.E.h ∧
    Answers (v.extend f).device (v.place l s g u) z P ((v.extend f).encode z).1.2 r := by
  obtain ⟨e,t,k,ev⟩ := a.query h
  obtain ⟨e',t',hit⟩ := s.answers h
  simp only [Stage.extend,zipKeys,Cost.bind,frame,e,e']
  refine ⟨True.intro,?_,?_⟩
  · unfold Quote.ceiling Quote.storage
    omega
  · exact Stack.answers v.verified.works a.pos a.cover v.reports k ev hit (s.size u)

end GMP.Queries.Epoch
