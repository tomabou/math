import GMP.Queries.Channels.Source

/-!
# The scalar contracts suffice for a complete graph level

The count D is the number of new slots per channel in a single
advance. Only the initialization data need to be available on
dates that are multiples of the interval width.
-/

namespace GMP.Queries.Channels

open GMP.Cost Epoch
open Anchor (Item Tuple Guide)
open Keys (Bit)

variable {R Z V : Type} {d b a k D : ℕ} {p : Source R Z d b} {w r : ℕ → ℕ}
  {L : Protocol V (Item R) Z} {l : Layout} {g : V → Guide R d}

structure Conditions (p : Source R Z d b) (L : Protocol V (Item R) Z)
    (l : Layout) (g : V → Guide R d) (a k D c : ℕ) : Prop where
  pos : 0 < l.E.F
  cover : l.E.N ≤ l.E.F^a
  header : ∀ {u z P}, L.active u z P → Stack.Sized p.header z l.E c
  count : ∀ u, (g u).C*D = l.now ∧ (g u).C*(g u).K = l.old
  init : ∀ {u z P}, L.active u z P → l.W ∣ L.date u →
    (p.size z).1 = (z,l.E.h,(g u).scale) ∧ (p.size z).2 ≤ c ∧
    (∃ y, Emits p.past p.prior z (g u).C (g u).K c y ∧ Previous (g u) y l.E.h) ∧
    (∃ f, Supply.Covers p.label z f P c ∧ Supply.Admissible l.E (g u) P f)
  scans : ∀ u, Anchor.Bounded (g u).fuel (g u).C (g u).H l.A k
  query : ∀ {u z P t}, L.query u z P t →
    (p.key z).1.1 = z ∧ (p.key z).2 ≤ c ∧
    (g u).answers P t (fun e => Anchor.score (d+1) b l.E.h e (p.key z).1.2) ∧
    Stack.Evaluates p.reader z P t c
  edge : ∀ {u u' z z' P}, L.next u u' z z' P →
    (p.boundary z).1 = (z,decide (l.W ∣ L.date u+1)) ∧
    (p.boundary z).2 ≤ c ∧ (p.shift z).1 = z' ∧ (p.shift z).2 ≤ c
  pass : ∀ {u u' z z' P}, L.next u u' z z' P → ¬ l.W ∣ L.date u+1 →
    ∃ y, Emits p.now p.cut z (g u).C D c y ∧ Fresh (g u) (g u') y D

theorem rate_le (n : ℕ) : n ≤ rate n := by unfold rate; omega

theorem Conditions.ready (c : Conditions p L l g a k D (r l.E.h)) (h : Paid p)
    (price : Works R a d b w) (cost : GMP.Structures.Poly r) :
    Ready (stage p h price cost k) L l g := by
  refine ⟨c.pos,c.cover,?_,?_,c.scans,?_,?_,?_⟩
  · intro u z P e
    exact ⟨(c.header e).fields,(c.header e).cost.trans (rate_le _)⟩
  · intro u z P e t
    obtain ⟨size,work,⟨y,m,q⟩,⟨f,v,ad⟩⟩ := c.init e t
    have eq := allocated m q size work
    rw [(c.count u).2] at eq
    have cv : Supply.Covers p.label z f P (rate (r l.E.h)) :=
      fun i hi => ⟨(v i hi).1,(v i hi).2.trans (rate_le _)⟩
    exact Supply.run_spec eq cv ad p.blank
  · intro u z P t e
    obtain ⟨back,time,answer,read⟩ := c.query e
    exact ⟨back,time.trans (rate_le _),answer,
      fun x m => ⟨(read x m).1,(read x m).2.1,(read x m).2.2.trans (rate_le _)⟩⟩
  · intro u u' z z' P e
    obtain ⟨out,time,move,work⟩ := c.edge e
    exact ⟨out,time.trans (rate_le _),move,work.trans (rate_le _)⟩
  · intro u u' z z' P e t
    obtain ⟨y,m,n⟩ := c.pass e t
    have s := issued m n
    rw [(c.count u).1] at s
    exact s

end GMP.Queries.Channels
