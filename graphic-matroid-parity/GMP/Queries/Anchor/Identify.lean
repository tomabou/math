import GMP.Queries.Anchor.Place
import GMP.Queries.Bridge.Open
import GMP.Structures.Mapped

/-!
# Attaching both vertex addresses at an opening

The seed includes a side flag. This allows the two halves of
the correction to have different functions even at equal digits.
The uncompressed address goes only into a record, not into the
array of graph headers.
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures.Generation
open Keys (Bit)
open Ordered (bits)

abbrev Edge (A : Type) (d : ℕ) := Bridge.Edge (Item A) (Tuple (d+1))

variable {A : Type} {d H K L c : ℕ} {p : Directory}

def side (r : Entry A d) (b : Bool) : Tuple d := if b then r.2.2.2 else r.2.2.1

def seed (c : ℕ) (b : Bool) := 2*c+b.toNat

def address (p : Directory) (L H K : ℕ) (r : Entry A d) (b : Bool) :=
  offset (radix H K) (digit p L H r.2.1.1) d (seed r.2.1.1 b) (side r b)

def label (p : Directory) (L H K : ℕ) (r : Entry A d) : Edge A d :=
  (r.1,address p L H K r false,address p L H K r true,r.2)

def plan (s : Scale × ℕ) : Run (Argument × ℕ × ℕ) :=
  Cost.bind (Cost.mul 2 s.1.2.1) fun m =>
  Cost.bind (Cost.add m s.1.2.2) fun R =>
  Cost.bind (Cost.mul 2 s.2) fun left =>
  Cost.bind (Cost.add left 1) fun right =>
  ret ((s.1.1,s.1.2.1,s.2,R),left,right)

def identify (d : ℕ) : WithState (Scale × Directory) (Entry A d) (Edge A d) :=
  fun w =>
  Cost.bind (plan (w.1.1,w.2.2.1.1)) fun k =>
  Cost.bind (frame (place d)
    ((w.1.1,w.2,k.1,k.2.2),w.1.2,k.1,k.2.1,w.2.2.2.1)) fun a =>
  let z := frame (place d) ((a.1.1,a.1.2.1,a.2.2),a.2.1,a.1.2.2.1,a.1.2.2.2,a.1.2.1.2.2.2)
  (((z.1.1.1,z.1.2.1),z.1.1.2.1.1,z.1.1.2.2,z.1.2.2,z.1.1.2.1.2),z.2)

theorem entry_scalar (a : Scalar Bit A) (d : ℕ) : Scalar Bit (Entry A d) :=
  .pair .index (.pair (.pair .index a) (tuple (d+1)))

theorem edge_scalar (a : Scalar Bit A) (d : ℕ) : Scalar Bit (Edge A d) :=
  .pair .index (.pair .index (.pair .index (.pair (.pair .index a) (tuple (d+1)))))

theorem identify_checked (a : Scalar Bit A) (d : ℕ) :
    Checked Bit (identify (A := A) d) := by
  have e : Scalar Bit (Keys.Tree d ℕ) := tuple d
  change Checked Bit (identify (A := A) d)
  certify_cost [place_checked d]

def labelCost (d h h' : ℕ) := 10+2*walkCost (digitCost h h') d

theorem identify_spec (f : Ordered.Valid p.1) (s : Ordered.Valid p.2)
    (L H K : ℕ) (x : Multiset (Entry A d)) :
    Mapped (identify d) ((L,H,K),p) x (label p L H K)
      (labelCost d (bits p.1) (bits p.2)) := by
  intro r _
  have u : plan ((L,H,K),r.2.1.1) =
      (((L,H,r.2.1.1,radix H K),seed r.2.1.1 false,seed r.2.1.1 true),8) := rfl
  obtain ⟨a,v⟩ := place_spec f s L H r.2.1.1 (radix H K) (seed r.2.1.1 false) d r.2.2.1
  obtain ⟨b,w⟩ := place_spec f s L H r.2.1.1 (radix H K) (seed r.2.1.1 true) d r.2.2.2
  simp only [identify,Cost.bind,frame,u,a,b,labelCost]
  exact ⟨rfl,by omega⟩

end GMP.Queries.Anchor
