import GMP.Queries.Schedule.Picture

/-!
# Conditions on the scalar computations at one date

The previous and new thresholds need only cover changes of the
relevant comparisons. The time to materialize the rectangular
tables is paid by the calendar, including unused cells.
-/

namespace GMP.Queries.Schedule

open Levels Channels
open Epoch (Protocol)
open Anchor (Guide Item Tuple Entry Cuts Request Within tokens)
open Keys (Bit)

def Relevant (v : Kind) (i t : ℕ) := i ≤ t ∧ (v = .upper → i = 0)

theorem selected (v : Kind) (w t : ℕ) : Relevant v (refDate v w t) t :=
  ⟨ref_le _ _ _,by rintro rfl; rfl⟩

structure AtStart {R V Z : Type} {v : Kind} {b : ℕ} (r : Routines R Z v.d b)
    (q : Picture R V v) (s : Frame) (L h : ℕ) (u : V) (z : Z) (t : ℕ)
    (P : Item R → Prop) : Prop where
  label : Supply.Covers r.label z (q.label u t) P (r.rate h)
  old : ∃ f : ℕ → ℕ → ℕ,
    (∀ c < s.C, ∀ i < s.K v, (r.prior (z,c,i)).1 = (z,f c i) ∧
      (r.prior (z,c,i)).2 ≤ r.rate h ∧ f c i < L) ∧
    ∀ c i, q.cuts u t c i → c < s.C ∧ ∃ j < s.K v, f c j = i

structure Advance {R V Z : Type} {v : Kind} {b : ℕ} (r : Routines R Z v.d b)
    (q : Picture R V v) (s : Frame) (h : ℕ) (u u' : V) (z : Z) (t : ℕ) : Prop where
  fixed : q.seed u' t = q.seed u t
  new : ∃ f : ℕ → ℕ → ℕ,
    (∀ c < s.C, ∀ i < s.D v, (r.cut (z,t,c,i)).1 = (z,f c i) ∧
      (r.cut (z,t,c,i)).2 ≤ r.rate h) ∧
    ∀ c i, q.cuts u' t c i → q.cuts u t c i ∨ (c < s.C ∧ ∃ j < s.D v, f c j = i)

def Found {R V Z : Type} {v : Kind} {b : ℕ} (r : Routines R Z v.d b)
    (q : Picture R V v) (L h : ℕ) (u : V) (z : Z) (t : ℕ)
    (P : Item R → Prop) (value : Item R → Bit) :=
  ∃ (y : Request b) (f : R → Bit), (r.key (z,t)).1 = (z,y) ∧
    (r.key (z,t)).2 ≤ r.rate h ∧ Small h b y ∧ value = Only y.1 f ∧
    Lift (q.cuts u t) y.1 L (q.items u t y.1) (tokens b y.2) P f

structure CheckedAt {R V Z : Type} {v : Kind} {b : ℕ} (r : Routines R Z v.d b)
    (q : Picture R V v) (p : Protocol V (Item R) Z) (s : Frame) (L h : ℕ) : Prop where
  clock : ∀ {u z P}, p.active u z P →
    (r.clock z).1 = (packet s L h,p.date u) ∧ (r.clock z).2 ≤ r.rate h
  shift : ∀ {u u' z z' P}, p.next u u' z z' P →
    (r.shift z).1 = z' ∧ (r.shift z).2 ≤ r.rate h
  view : ∀ {u z P}, p.active u z P → ∀ t, Relevant v t (p.date u) → ViewAt q u t s.C L P
  first : ∀ {u z P}, p.active u z P → AtStart r q s L h u z (atOpen v (p.date u)) P
  advance : ∀ {u u' z z' P}, p.next u u' z z' P →
    ∀ t, Relevant v t (p.date u) → Advance r q s h u u' z t
  query : ∀ {u z P value}, p.query u z P value →
    p.active u z P ∧ Stack.Evaluates r.reader z P value (r.rate h) ∧
    ∀ t, Relevant v t (p.date u) → Found r q L h u z t P value

end GMP.Queries.Schedule
