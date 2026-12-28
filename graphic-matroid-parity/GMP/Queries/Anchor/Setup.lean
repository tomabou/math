import GMP.Queries.Anchor.Stage

/-!
# Sorting, identification and compression as one routine
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures.Generation Keys.Index
open GMP.Structures.Mutations (collect)
open Keys (Bit)
open Ordered (Table alphabet bits)

variable {A : Type} {d L H K n C : ℕ} {z : A} {q : Table}
  {s : Entries A d} {x : Multiset (Entry A d)} {E : Bridge.Config}

structure Permitted (E : Bridge.Config) (C L H K : ℕ) (q : Table)
    (x : Multiset (Entry A d)) : Prop where
  room : Room d E.h x.card C L H K
  ok : Bounds E.M C L x
  pos : 0 < H
  hist : History q L C K
  size : bits q = E.h
  space : Space E.N C L H K x

def setup (z : A) (d : ℕ) (s : Start A d) : Run (Labeled A d) :=
  Cost.bind (frame (assemble z d) (s.1,s)) fun v =>
  frame (reduce (blank z d)) (v.2.1,v.1,v.2.2)

theorem setup_checked (a : Scalar Bit A) (z : A) (d : ℕ) :
    Checked Bit (setup z d) := by
  certify_cost [assemble_checked a z d,reduce_checked a (blank z d)]

def setupPrice (d h : ℕ) := firstPrice d h+secondPrice h+1

theorem Permitted.setup (b : Permitted E C L H K q x) (l : rows z d s n = x) :
    let r := Anchor.setup z d ((n,E.h),(L,H,K),q,s)
    r.1.1.2 = q ∧ (∃ t, Model E C L H K x r.1.1 t ∧
      collect (read (blank z d)) r.1.2 n = graph r.1.1 t L H K x) ∧
    r.2 ≤ (n+1)*setupPrice d E.h := by
  have eq : x.card = n := by rw [← l]; exact collect_size _ _ _
  have f := b.room
  rw [eq] at f
  obtain ⟨old,bh,listed,g,time⟩ := assemble_spec f l b.ok b.hist.valid b.size
  let p := (assemble z d ((n,E.h),(L,H,K),q,s)).1.1
  have h : History p.2 L C K := by rw [show p.2 = q from old]; exact b.hist
  have a : Sized p C L H K x := Listed.sized listed h b.pos b.ok
  obtain ⟨⟨t,v,u,w⟩,r⟩ := reduce_spec g f.two
    (fun _ m => (Finset.mem_range.mp (a.range m)).trans_le f.node)
  have card := b.space p listed.valid h.valid a
  have good := rename_good (E := E) v u (label_legal b.ok.1) card
  simp only [Anchor.setup,Cost.bind,frame]
  refine ⟨old,⟨_,⟨b.ok,b.pos,listed,h,bh,v,u,good⟩,w⟩,?_⟩
  rw [setupPrice,Nat.mul_add,Nat.mul_one,Nat.mul_add]
  omega

end GMP.Queries.Anchor
