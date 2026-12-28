import GMP.Repairs
import GMP.Queries.Tracks.Issued
import GMP.Room.Moves

/-!
# Retaining edge-update data during local searches

The update buffer is shared by all dates of a batch. Reads operate
on the tables and the tour indices, leaving this buffer unchanged.
-/

namespace GMP.Records

open GMP.Cost GMP.Panels GMP.Queries

variable {E X Z : Type} {a : X} {b : Z} {c : ℕ}

abbrev Desk (E : Type) := Tracks.StoreOf (E × Tables)

def strip (s : Desk E) : Shelf := (s.1,(s.2.1.1,s.2.1.2.2),s.2.2)

def attach (e : E) (s : Shelf) : Desk E :=
  (s.1,(s.2.1.1,e,s.2.1.2),s.2.2)

def lift (E : Type) (p : Posts.Local Shelf X Z) : Posts.Local (Desk E) X Z :=
  ⟨fun z =>
    let q := frame p.run (z.1.2.1.2.1,strip z.1,z.2)
    ((attach q.1.1 q.1.2.1,q.1.2.2),q.2),
    by unfold strip attach; certify_cost [p.checked]⟩

theorem lifted {p : Posts.Local Shelf X Z} {y : Desk E}
    (rd : Posts.Reads p (strip y) a b c) : Posts.Reads (lift E p) y a b c := by
  refine ⟨?_,rd.2⟩
  simp only [lift,frame,rd.1]
  rfl

def Fees.bus (fee : Fees) (E : Type) : Tracks.Source (E × Tables) :=
  let q := Room.ask E (computed requestCode)
  ⟨q.run,q.checked,fee.supply.rate,fee.supply.poly⟩

theorem supplied (fee : Fees) {T : Tables} {w : Tracks.Probe} {k : ℕ} {x : E} :
    Ranks.Port.result ((fee.bus E).run ((x,T),w)) (x,T)
      (Cords.ask (T.2,w)) ((fee.bus E).rate k) := by
  have rd := source_spec (T := T) (w := w) (k := k) fee.where_signal
  refine ⟨?_,rd.2⟩
  have eq : ((computed requestCode).run (T,w)).1 = (T,Cords.ask (T.2,w)) := rd.1
  simp only [Fees.bus,Room.ask,frame,eq]

end GMP.Records
