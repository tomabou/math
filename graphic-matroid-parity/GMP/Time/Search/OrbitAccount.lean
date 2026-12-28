import GMP.Time.Search.OrbitTick

/-!
# Live graph prefixes with arbitrary high and ordered low activations
-/

namespace GMP.Search.Orbit

open Mini

open Mini.Local

def liveSlot (b : System) (x : ℕ) := b.high x ∨ b.low x

structure Good (b : System) : Prop where
  size : b.n ≤ b.k
  ranked : b.Ranked
  disjoint : ∀ i, b.high i → ¬ b.low i

structure Advance (b c : System) : Prop where
  size : b.k = c.k
  high : ∀ i, b.high i → c.high i
  low : ∀ i, b.low i → c.low i
  stable : ∀ i, liveSlot b i → b.index i = c.index i
  edge : ∀ i j, liveSlot b i → liveSlot b j → (b.edges i j ↔ c.edges i j)
  last : ∀ i j, b.low i → c.low j → ¬b.low j → c.index i < c.index j

variable {b c : System} {p q : Line} {R I S : Rel} {i j t : ℕ}

theorem Good.range (g : Good b) (e : b.edges i j) : i < b.k ∧ j < b.k :=
  ⟨(b.in_range e).1.trans_le g.size,(b.in_range e).2.trans_le g.size⟩

theorem Advance.same (b : System) : Advance b b :=
  ⟨rfl,fun _ p => p,fun _ p => p,fun _ _ => rfl,fun _ _ _ _ => Iff.rfl,
    fun _ _ _ h n => (n h).elim⟩

theorem Advance.live (v : Advance b c) : ∀ i, liveSlot b i → liveSlot c i :=
  fun i m => m.imp (v.high i) (v.low i)

theorem Advance.included (v : Advance b c) (h : b.edges i j) : c.edges i j :=
  (v.edge _ _ (.inl h.1) (.inr h.2.1)).mp h

def eligible (b : System) (p : Line) (t : ℕ) : Rel :=
  fun i j => b.edges i j ∧ p.born i ≤ t ∧ p.born j ≤ t ∧ ¬p.atTime t i j

def prior (b : System) : Rel := fun i j => b.index i < b.index j

def Issued (b : System) (p : Line) (i j : ℕ) :=
  ∃ t ≤ p.last, mutualR b.k (eligible b p t) (prior b) (prior b) i j

structure Account (b : System) (R I : Rel) (p : Line) : Prop where
  good : Good b
  current : p.atTime p.last = R
  awake : ∀ i, p.awake i ↔ liveSlot b i
  sorted : ∀ i j, b.low i → b.low j → p.born i < p.born j → b.index i < b.index j
  history : ∀ i j, I i j → Issued b p i j

def Paid (b : System) (R I : Rel) := ∃ p, Account b R I p

theorem Account.bound (a : Account b R I p) :
    tally b.k I ≤ 3 * (b.k * (Nat.log 2 b.k + 1)) := by
  let z : Table p b.k :=
    ⟨b.edges,b.index,fun h => a.good.range h,a.good.ranked.high_unique,
     a.good.ranked.low_unique,fun h r m => a.sorted _ _ h.2.1 r.2.1 m⟩
  exact z.bound fun i _ j _ h => a.history i j h

theorem Account.equiv (a : Account b R I p) : Equivalence R :=
  a.current ▸ p.equiv p.last le_rfl

theorem Account.active (a : Account b R I p) (g : R i j) (h : i ≠ j) : liveSlot b i := by
  rw [← a.current] at g
  exact (a.awake i).mp (p.active _ le_rfl _ _ g h)

end GMP.Search.Orbit

