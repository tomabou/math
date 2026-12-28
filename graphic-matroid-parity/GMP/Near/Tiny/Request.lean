import GMP.Near.Tiny.One

/-!
# Identifying the numerical predicate of an actual request
-/

namespace GMP.Near.Tiny

variable {k : ℕ} {x : Slots} {q : Packet} {i : ℕ} {y : Bins.Feed} {z : Bins.Depot}
    {U : Short.Menu} {c : Aggregate.Choice} {rev : Bool} {cols : Short.Columns}

def numeric (y : Bins.Feed) (U : Short.Menu) (c : Aggregate.Choice)
    (rev : Bool) (cols : Short.Columns) (r : ℕ) :=
  U.choose c rev cols r (Short.pos y.1.2 r)

theorem Known.bit (h : Known k y z x) (w : Compressed k x q.2.1)
    (p : Positions x.1.1 x.1.2.1.1.2 x.2 q.1) (hi : i < Short.extent x.1.2.1.1.2 x.2)
    (o : Short.Ordered U z x.1.2.2) (le : U.width ≤ x.1.1.2)
    (m : Matrix x.1.1 x.1.2.1.1.2 x.2 rev cols q.2.2.1)
    (a : ∀ b, Aggregate.copy c b < U.copies)
    (f : ∀ b, Answers k x U (Aggregate.copy c b) (mask q b)) :
    bit (x.1.1,q,i) = 1 ↔ numeric y U c rev cols (site x |>.row i) := by
  let t : Task := (x.1.1,q,i)
  let r := raw t
  have positive : 0 < extent x := (Nat.zero_le _).trans_lt hi
  have maskValue := (f r).value positive _ (label_lt t)
  have gate := h.probe w p hi o le (a r)
  have ok := maskValue.trans gate
  refine ok.trans ?_
  have eq : r = Short.rawBit rev (Short.name x.1.2.1.1.2 x.2 i).2.1 cols :=
    m.result h.chart h.owner p hi
  rw [eq,h.chart.ranks h.owner hi]
  rfl

def plan (v : Shelf) (d : Bins.Cuts) : Plan := (v.1.1.1,v.2.1,d)

structure Certified (k : ℕ) (y : Bins.Feed) (z : Bins.Depot) (d : Bins.Cuts)
    (U : Short.Menu) (v : Shelf) : Prop where
  table : Built v.1.1.1 v.1
  planned : Planned k y z (plan v d)
  compiled : Compiled k (plan v d) U v.2.2
  ordered : Short.Ordered U z d
  room : U.width ≤ v.1.1.1.2

variable {E : Type} {v : Incoming E} {d : Bins.Cuts}

theorem mask_eq (v : Incoming E) (k : ℕ) (rev : Bool) (s x : ℕ) (b : Bool) :
    mask (message (material k rev v) s x) b =
      flags v.2.2.2 (owner v) (Aggregate.copy (choice v) b) := by
  cases b <;> rfl

theorem Certified.tests (h : Certified k y z d U v.2) (rev : Bool)
    (hu : owner v < (place v).lib.1.size) (a : ∀ b, Aggregate.copy (choice v) b < U.copies) :
    (place v).Tests (material k rev v) (numeric y U (choice v) rev (columns v)) := by
  let x : Slots := (plan v.2 d,owner v)
  have data : Known k y z x := h.planned.known hu
  have word := h.compiled.cut _ hu
  have masks (b) := h.compiled.mask _ hu _ (a b)
  have m := matrix_spec data.indexed.choose_spec data.owner rev (columns v)
  refine ⟨word.width,m.width,(masks false).small,(masks true).small,?_⟩
  intro s p ex i hi
  apply data.bit (q := message (material k rev v) s ex) word p hi h.ordered h.room m a
  intro b
  rw [mask_eq]
  exact masks b

end GMP.Near.Tiny
