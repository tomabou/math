import GMP.Near.Respond.Lookup

/-!
# Access to one station and one column

The role combines the local host number (five choices) and the
row column (thirty-two choices). This coincides with the order in
which the fractional cascade stored its answers.
-/

namespace GMP.Near.Respond

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Sample GMP.Near.Partition GMP.Reduction.ArrayCode

def count (k : ℕ) (v : Data k) := stations k v.1.z.x.H

def station (f : Bool) (k : ℕ) (y : Data k × ℕ) :=
  Codec.scan (!f) k (y.1.1.z.x,one y.1,y.2)

def role (i a : ℕ) := i%5*32+a

def localEntry {k : ℕ} (v : Data k) (i a : ℕ) := two v (i/5) (role i a)

def offer (f : Bool) (k : ℕ) (y : Data k × ℕ × ℕ × ℕ) :=
  Codec.emit (!f) false k (y.1.1.z.y,localEntry y.1 y.2.1 y.2.2.1,y.2.2.2)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def stationFormula (f : Bool) (k : ℕ) : Formula F (station f k) := by
  fixed_formula [scanFormula (F := F) (!f) k]

def offerFormula (f : Bool) (k : ℕ) : Formula F (offer f k) := by
  change Formula F (fun y : Data k × ℕ × ℕ × ℕ =>
    let j := y.2.1/5
    let l := role y.2.1 y.2.2.1
    let u := Cascade.Trace.host k (ticket y.1,j)
    let r := Cascade.Directory.index u l
    let n := Cascade.Trace.offset k j l
    Codec.emit (!f) false k (y.1.1.z.y,((r,(0,y.1.2.1.2),n,y.1.2.2.2),right y.1.1.q),y.2.2.2))
  fixed_formula [Cascade.Trace.hostFormula (F := F) k,emitFormula (F := F) (!f) false k]

end Syntax

variable {k R K i a j : ℕ} {v : Data k} {f : Bool}

theorem role_lt (i : ℕ) (ha : a < 32) : role i a < 160 :=
  pack_lt (Nat.mod_lt i (by decide : 0 < 5)) ha

theorem at_host (v : Data k) (i : ℕ) (f : Bool) :
    (station f k (v,i)).1 = (Cascade.Trace.host k (ticket v,i/5),i%5) := rfl

theorem owner (v : Data k) (i a : ℕ) (f : Bool) :
    (localEntry v i a).1.1 = listId (station f k (v,i)).1 a := by
  change Cascade.Directory.index (Cascade.Trace.host k (ticket v,i/5)) (role i a) = _
  rw [at_host,listId,Cascade.Directory.index,role]
  omega

theorem Solved.described (h : Solved f v R K) (hi : i < count k v) :
    Described v.1.z.x (one v) (!f) (station f k (v,i)) :=
  h.known.scan h.base.sound h.base.fit hi

theorem Solved.local (h : Solved f v R K) (hi : i < count k v) (ha : a < 32)
    (enabled : (station f k (v,i)).2.1 = true) :
    Loaded v.1.z.y v.1.z.M (!f) (localEntry v i a) := by
  have atSlot := ((h.described hi).normal.mp enabled).1.1.2
  have pos := h.base.sound.tree.reg.positive atSlot.1.1
  exact h.loaded (Archive.idiv hi (by decide : 0 < 5)) pos.ne' (role_lt i ha)

theorem offer_sound (v : Data k) (f : Bool) (i a j : ℕ) :
    let t := offer f k (v,i,a,j)
    t.1 = true → Offer (!f) false v.1.z.y (localEntry v i a) t.2.1 t.2.2 :=
  emit_sound _ _ _ _ _

end GMP.Near.Respond
