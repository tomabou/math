import GMP.Queries.Channels.Source

/-!
# Individual-key level of the same index

The scalar key carries the original item to preserve the channel.
Only its channel and tuple are compared by the compiled grid.
-/

namespace GMP.Queries.Channels

open GMP.Cost Epoch
open Anchor (Item Tuple Request)
open Keys (Bit)

variable {R Z V : Type} {d b : ℕ} {w r : ℕ → ℕ}
  {L : Protocol V (Item R) Z}

structure End (R Z : Type) (d b : ℕ) where
  blank : R
  label : Supply.Labeler Z R d
  key : Z → Run (Z × Request b)
  bits : Z → Run (Z × ℕ)
  shift : Z → Run Z

structure EndPaid (p : End R Z d b) : Prop where
  scalar : Scalar Bit R
  label : Checked Bit p.label
  key : Checked Bit p.key
  bits : Checked Bit p.bits
  shift : Checked Bit p.shift

def annotate (p : Supply.Labeler Z R d) : Leaf.Template (Item R) Z (Item R × Tuple (d+1)) :=
  fun s =>
  let a := frame p (s.2,s)
  ((a.1.2.1,a.1.1,a.1.2.2),a.2)

theorem annotate_checked {p : Supply.Labeler Z R d} (sc : Scalar Bit R)
    (k : Checked Bit p) : Checked Bit (annotate p) := by
  certify_cost

abbrev EndWorks (R : Type) (d b : ℕ) (w : ℕ → ℕ) :=
  Keys.Index.Works (Anchor.test (A := R) (d+1) b).nz w

theorem end_rate (s : Scalar Bit R) (d b : ℕ) : ∃ w, EndWorks R d b w :=
  Keys.Index.dynamic (.pair (.pair .index s) (Anchor.tuple (d+1))) (.pair .index (Anchor.tuple b))
    (Anchor.score_realizes (d+1) b).left

def finish (p : End R Z d b) (h : EndPaid p) (price : EndWorks R d b w)
    (cost : GMP.Structures.Poly r) :
    Last (Item R) (Item R × Tuple (d+1)) Z (Request b) ⟨0,d,0,w,r⟩ :=
  ⟨(0,p.blank),annotate p.label,(Anchor.test (d+1) b).nz,p.bits,p.shift,p.key,
    .pair .index h.scalar,annotate_checked h.scalar h.label,price,h.bits,h.shift,h.key,
    .pair .index (Anchor.tuple b),cost⟩

structure Terminal (p : End R Z d b) (L : Protocol V (Item R) Z)
    (h c : ℕ) (g : V → Item R → Tuple (d+1)) : Prop where
  bits : ∀ {u z P}, L.active u z P → (p.bits z).1 = (z,h) ∧ (p.bits z).2 ≤ c
  label : ∀ {u z P}, L.active u z P → Leaf.Produces p.label z (g u) c
  query : ∀ {u z P t}, L.query u z P t → (p.key z).1.1 = z ∧ (p.key z).2 ≤ c ∧
    ∀ x, P x → Anchor.score (d+1) b h (x,g u x) (p.key z).1.2 = t x
  step : ∀ {u u' z z' P}, L.next u u' z z' P → (p.shift z).1 = z' ∧ (p.shift z).2 ≤ c

theorem Terminal.exact {p : End R Z d b} {j : ℕ} {g : V → Item R → Tuple (d+1)}
    (t : Terminal p L j (r j) g) (h : EndPaid p) (price : EndWorks R d b w)
    (cost : GMP.Structures.Poly r) :
    Exact (finish p h price cost) L j (fun u x => (x,g u x)) := by
  refine ⟨t.bits,?_,?_,t.step⟩
  · intro u z P ok x
    obtain ⟨e,c⟩ := t.label ok x
    change (annotate p.label (z,x)).1 = _ ∧ (annotate p.label (z,x)).2 ≤ r j
    simp only [annotate,frame,e]
    exact ⟨True.intro,c⟩
  · intro u z P r ok
    obtain ⟨e,c,y⟩ := t.query ok
    refine ⟨e,c,?_⟩
    intro x hx
    exact ((Anchor.score_realizes (d+1) b).nonzero j (x,g u x) (p.key z).1.2).trans
      (by rw [y x hx])

end GMP.Queries.Channels
