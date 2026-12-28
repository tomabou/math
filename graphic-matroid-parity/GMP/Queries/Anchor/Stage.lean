import GMP.Queries.Anchor.Assemble

/-!
# Dense relabeling and the capacity needed at an opening
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures.Generation Keys.Index
open GMP.Structures.Mutations (collect)
open Keys (Bit)
open Ordered (Table alphabet bits)

variable {A : Type} {d h L H K n C M : ℕ} {z : A} {p : Directory} {t : Table}
  {s : Array (Edge A d)} {x : Multiset (Entry A d)} {v : Multiset (Edge A d)}
  {E : Bridge.Config}

def reduce (b : Edge A d) (s : (ℕ × ℕ) × Array (Edge A d)) :
    Run (Array (Edge A d)) :=
  Cost.bind (Cost.mul s.1.1 2) fun u =>
  Cost.bind (frame (index b) (s.1.1,(u,s.1.2),s.2)) fun k =>
  let r := applyTo (read b) substitute b (k.1,k.2.1,k.2.2)
  (r.1.2,r.2)

theorem reduce_checked (a : Scalar Bit A) (b : Edge A d) :
    Checked Bit (reduce b) := by
  certify_cost [checked_index a b, applyTo_checked (edge_scalar a d)
    b (read_expr (edge_scalar a d) b) (substitute_checked a d)]

def secondPrice (h : ℕ) := 33+2*(Ordered.cost h 8+30)+38*h

theorem reduce_spec {b : Edge A d} (l : collect (read b) s n = v)
    (f : n*2+1 ≤ 2^h) (a : ∀ i ∈ ends v, i < 2^h) :
    let r := reduce b ((n,h),s)
    (∃ t : Table, Ordered.Valid t ∧ alphabet t = ends v ∧
      collect (read b) r.1 n = v.map (rename t)) ∧
    r.2 ≤ (n+1)*secondPrice h := by
  obtain ⟨e,q,bh,m,k⟩ := index_spec l f a
  obtain ⟨_,j,y⟩ := (substitute_spec q v).run l (fun i _ => le_refl 1) b
  rw [bh] at y
  simp only [reduce,Cost.bind,Cost.mul,frame,e]
  refine ⟨⟨_,q.1,m,j⟩,?_⟩
  unfold secondPrice
  ring_nf at k y ⊢
  omega

def Space (N C L H K : ℕ) (x : Multiset (Entry A d)) : Prop :=
  ∀ p : Directory, Ordered.Valid p.1 → Ordered.Valid p.2 → Sized p C L H K x →
    (ends (x.map (label p L H K))).card ≤ N

theorem space (h : maxNames d C H K ≤ M) : Space M C L H K x :=
  fun _ _ _ a => a.card.trans h

theorem Laminar.space {x : Multiset (Entry A 1)} (l : Laminar x)
    (h : 3*(2*C*radix H K) ≤ M) : Space M C L H K x :=
  fun _ f g a => (a.linear f g l).trans h

structure Model (E : Bridge.Config) (C L H K : ℕ) (x : Multiset (Entry A d))
    (p : Directory) (t : Table) : Prop where
  ok : Bounds E.M C L x
  positive : 0 < H
  listed : Listed p.1 x L
  prev : History p.2 L C K
  width : bits p.1 = E.h
  valid : Ordered.Valid t
  labels : alphabet t = ends (x.map (label p L H K))
  fit : E.Good (graph p t L H K x)

theorem Model.sized (b : Model E C L H K x p t) :
    Sized p C L H K x :=
  b.listed.sized b.prev b.positive b.ok

end GMP.Queries.Anchor
