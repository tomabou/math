import GMP.Queries.Stack.Advance
import GMP.Queries.Leaf.Device
import GMP.Queries.Supply.Prepare

namespace GMP.Queries.Stack.Examples

open GMP.Cost
open Keys (Bit Choice)
open Anchor (Item)

abbrev Z := ℕ × ℕ
abbrev X := Item ℕ

def shift (z : Z) := Cost.bind (Cost.add z.1 1) fun i => ret (i,z.2)

def single : Leaf.Template X Z ℕ := fun s => ret (s.1,s.2.2)
def width (z : Z) := ret (z,6)
def base := Leaf.machine (0,0) single Keys.smaller.nz width shift

def test : Anchor.Test 1 1 ℕ ℕ :=
  (Choice.walk 1 Keys.smaller).nz.reindex (fun x => (x.1.1.2,x.2.1.2)) id

def ctx : Supply.Context Z :=
  fun z =>
  Cost.bind (Cost.alloc 0 ((0,0) : Ordered.Pair)) fun a =>
  Cost.bind (Ordered.build ((0,6),a)) fun t =>
  ret (z,6,(8,1,0),t)

def axis : Supply.Labeler Z ℕ 1 :=
  fun s =>
    let x := s.2.2
    ret (s.1,(x,x),x,x)

def cut : Generate Z :=
  fun z =>
  Cost.bind (Cost.alloc 1 ((0,1) : Anchor.Threshold)) fun a =>
  ret (z,1,a)

def boundary (z : Z) := frame (fun x : ℕ => Cost.eq x 1) (z,z.1)

def code : Code ℕ Z ℕ 1 1 :=
  ⟨0,test,fun z => ret (z,2,2,6),Supply.prepare 0 ctx axis,cut,
    (fun w => frame (fun s : ℕ × ℕ => Cost.lt s.1 s.2) (w.1,w.2.2,w.1.2)),
    boundary,shift⟩
def device := attach code base

abbrev St := Cell X (Layer 1 1 ℕ Keys.Index.State)
def initial : Pool.Data X :=
  (Pool.change ((Pool.change ((Pool.init ((0,0) : X) 3).1,true,0,0,0)).1,true,1,0,3)).1
def storage := device.reserve (3,0,2)
def boot : St × Z := (device.wake ((initial,storage.1.1),storage.1.2)).1
def trial (w : St × Z) (q : ℕ) := (device.ask ((w.1,w.2.1,q),q,q)).1.2
def sizes (w : St × Z) := (w.1.1.1.1,w.1.2.2.1.1.1,w.1.2.2.2.2.1.1.1)
#guard sizes boot == (2,2,1)
#guard trial boot 2 == (true,0,0)
#guard (trial boot 0).1 == false

-- An interior transition moves the two occurrences to the leaf.
def advanced := (device.advance boot).1
#guard advanced.2 == (1,2)
#guard sizes advanced == (2,0,2)
#guard trial advanced 2 == (true,0,0)
def gone := (device.update (advanced,false,0,0,0)).1
#guard sizes gone == (1,0,1)
#guard (trial gone 2).1 == false
def reused := (device.update (gone,true,0,0,1)).1
#guard trial reused 2 == (true,0,1)

-- The next transition closes and opens both levels.
def restarted := (device.advance reused).1
#guard restarted.2 == (2,2)
#guard sizes restarted == (2,2,1)
#guard trial restarted 2 == (true,0,1)
def closed := (device.retire restarted).1
#guard sizes closed == (2,0,0)
#guard trial (device.wake closed).1 2 == (true,0,1)

#print axioms Verified.attach
#print axioms Valid.runs
#print axioms answers
#print axioms interior
#print axioms at_boundary
#print axioms Leaf.advances
#print axioms Leaf.answers

end GMP.Queries.Stack.Examples
