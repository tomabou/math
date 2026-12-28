import GMP.Queries.Levels.Slots
import GMP.Queries.Channels.Rules
import GMP.Queries.Channels.Leaf

/-!
# A fixed family of depths

A bank is uniform in the size and dates of the input. An actual
instance chooses the channel counts and calendar from its own
parameters by checked routines. Only the number of nested
applications of the device constructor is fixed in advance.
-/

namespace GMP.Queries.Levels

open Anchor (Item Guide)
open Epoch (Protocol Supports Program)
open Channels (Source Paid Conditions)
open GMP.Structures (Poly)

structure Family (R Z : Type) (v : Kind) (a b k : ℕ) where
  source : ℕ → Source R Z v.d b
  price : ℕ → ℕ
  scalar : ℕ → ℕ
  paid : ∀ j, Paid (source j)
  works : Channels.Works R a v.d b price
  poly : Poly scalar

variable {R Z V : Type} {v : Kind} {a b k j h B M m K : ℕ} {s : Frame}
  {L : Protocol V (Item R) Z} {c : Family R Z v a b k}
  {f : Program (Item R) Z}

def Family.node (c : Family R Z v a b k) (j : ℕ) :=
  Channels.stage (c.source j) (c.paid j) c.works c.poly k

def Family.stack (c : Family R Z v a b k) (f : Program (Item R) Z) :
    ℕ → Program (Item R) Z
  | 0 => f
  | j+1 => (c.node (j+1)).extend (c.stack f j)

def Built (f : Program (Item R) Z) (L : Protocol V (Item R) Z)
    (s : Frame) (m h B w : ℕ) := Nonempty (Supports f L m h B s.A s.T w)

structure Good (c : Family R Z v a b k) (L : Protocol V (Item R) Z)
    (s : Frame) (h M j : ℕ) : Prop where
  pos : 0 < s.length
  each : ∀ i, 0 < i → i ≤ j → ∀ m ≤ M, ∃ g : V → Guide R v.d,
    Conditions (c.source i) L (s.layout v (s.W v i) m h) g a k (s.D v) (c.scalar h)

theorem Good.cons (g : Good c L s h M (j+1)) (bound : s.fixed v ≤ B) (room : M ≤ B)
    (fit : slots a m (j+1) ≤ M)
    (child : Built f L s (m*factor a) h B (s.W v j)) :
    Built ((c.node (j+1)).extend f) L s m h B (s.W v (j+1)) := by
  let l := s.layout v (s.W v (j+1)) m h
  have size : l.E.capacity a = m*factor a := space l.E a
  have e : slots a m (j+1) = slots a (l.E.capacity a) j := down _ _ l.E
  rw [e] at fit
  have source : m ≤ M := (slots_ge a m (j+1)).trans (e.le.trans fit)
  obtain ⟨u,r⟩ := g.each _ (Nat.succ_pos j) le_rfl m source
  have active := r.ready (c.paid _) c.works c.poly
  rw [← size] at child
  obtain ⟨x⟩ := child
  have limit := (slots_ge a (l.E.capacity a) j).trans (fit.trans room)
  have ok := Frame.fits (q := Channels.quote a v.d k c.price c.scalar)
    g.pos x.width limit bound
  exact ⟨active.extend x ok⟩

theorem Good.build (g : Good c L s h M j) (bound : s.fixed v ≤ B) (room : M ≤ B)
    (fit : slots a m j ≤ M)
    (child : Built f L s (slots a m j) h B (s.W v 0)) :
    Built (c.stack f j) L s m h B (s.W v j) := by
  induction j generalizing m with
  | zero => rwa [slots_zero] at child
  | succ j ih =>
    have v' : Good c L s h M j := ⟨g.pos,fun i p u => g.each i p (u.trans j.le_succ)⟩
    rw [Family.stack]
    apply g.cons bound room fit
    have e : slots a m (j+1) = slots a (m*factor a) j := by
      rw [Nat.add_comm j 1,slots_add,show slots a m 1 = m*factor a by rw [slots,pow_one]]
    rw [e] at fit child
    exact ih v' fit child

end GMP.Queries.Levels
