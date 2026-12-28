import GMP.Time.Search.MiniDepth

/-!
# Logical transitions of the reservation and prepass calendars
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Local

abbrev Signal := Bool × ℕ × ℕ × ℕ
abbrev Ledger := ℕ × ℕ × ℕ
abbrev Control := Kit × Array ℕ × ℕ × ℕ × ℕ
abbrev Reply := Drain.Reply Ledger Signal
abbrev Input := Control × Ledger

structure System where
  k : ℕ
  n : ℕ
  z : Entries Sample
  up : Bool
  high : Pred
  low : Pred
  day : ℕ

namespace System

def edges (b : System) := live b.up b.n b.z b.high b.low
def keys (b : System) := relate orderKey b.n b.z
def date (b : System) (x y : ℕ) := level (b.z x) + level (b.z y)

structure Displays (b : System) (e : Control) : Prop where
  valid : Kit.Valid b.k e.1
  stamp : ∀ i < b.n, e.2.1[i]? = some (level (b.z i))
  edges : Represents b.k e.2.2.1 b.edges
  keys : Represents b.k e.2.2.2.1 b.keys
  day : e.2.2.2.2 = b.day

theorem order (b : System) {R : Rel} (sub : ∀ i j, R i j → b.edges i j) :
    By b.k b.keys (key ∘ b.z) (row b.k R) ∧ By b.k b.keys (key ∘ b.z) (col b.k R) :=
  live.keys sub

theorem in_range (b : System) {x y : ℕ} (h : b.edges x y) : x < b.n ∧ y < b.n :=
  ⟨h.2.2.2.2.1,h.2.2.2.1⟩

theorem positive (b : System) {x y : ℕ} (h : b.edges x y) : 0 < b.date x y := by
  have t : level (b.z y) < level (b.z x) := h.2.2.2.2.2
  unfold date; omega

end System

structure Phase where
  equiv : Rel
  issued : Rel
  due : Rel

namespace Phase

def pending (b : System) (s : Phase) := subR b.edges s.equiv
def reciprocal (b : System) (s : Phase) := mutualR b.k (s.pending b) b.keys b.keys
def fresh (b : System) (s : Phase) := subR (s.reciprocal b) s.issued
def today (b : System) (s : Phase) := andR (s.pending b) s.due
def first (b : System) (s : Phase) := earliest b.k (s.today b) b.keys b.keys

def reserve (b : System) (s : Phase) (x y : ℕ) : Phase :=
  ⟨s.equiv,stampR s.issued x y,
    if b.date x y = b.day then stampR s.due x y else s.due⟩

def join (s : Phase) (x y : ℕ) : Phase :=
  ⟨joinR s.equiv x y,s.issued,s.due⟩

def closed (b : System) (s : Phase) := ¬ anyR b.k (s.fresh b)
def done (b : System) (s : Phase) := s.closed b ∧ ¬ anyR b.k (s.today b)

noncomputable def left (k : ℕ) (s : Phase) :=
  remaining k s.issued + remaining k s.equiv

structure Shows (k : ℕ) (m : Ledger) (s : Phase) : Prop where
  good : Equivalence s.equiv
  partition : Represents k m.1 s.equiv
  issued : Represents k m.2.1 s.issued
  due : Represents k m.2.2 s.due

inductive Act (b : System) : Phase → Signal → Phase → Prop
| issue {s : Phase} {x y : ℕ} (hx : x < b.k) (hy : y < b.k) (p : s.fresh b x y) :
    Act b s (false,b.date x y,x,y) (s.reserve b x y)
| merge {s : Phase} {x y : ℕ} (c : s.closed b) (hx : x < b.k) (hy : y < b.k)
    (p : s.first b x y) : Act b s (true,b.day,x,y) (s.join x y)

abbrev History (b : System) := Drain.Trace (Act b) (done b)

end Phase

end Local

end GMP.Search.Mini

