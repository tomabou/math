import GMP.Four.Choice

/-!
# Induction statements for a nontree row

Separation prior to the row level determines the row's color.
In particular an undistinguished pair of touched edges must have
a common path.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

def aux (m : Scene V E U Y C) (y : Y) (p : Pattern) := (m.row y).perm p

def Clean (m : Scene V E U Y C) (y : Y) (p : Pattern) := ∀ x, m.Free (m.low.level y) x →
  ¬ (m.aux y p).Both (m.T.side x)

def Accurate (m : Scene V E U Y C) (y : Y) (p : Pattern) :=
  ∀ A, m.cuts.level A + m.low.level y ≤ m.length →
    m.cuts.color A ≠ m.low.color y → ¬ (m.aux y p).Both (m.value A)

structure Two (m : Scene V E U Y C) (y : Y) (x z : E) : Prop where
  fx : m.Free (m.low.level y) x
  fz : m.Free (m.low.level y) z
  tx : m.reads x y
  tz : m.reads z y

def Connected (m : Scene V E U Y C) (y : Y) (p : Pattern) (x z : E) :=
  ∃ j, (m.aux y p).hit j (m.T.side x) ∧ (m.aux y p).hit j (m.T.side z)

structure Located (m : Scene V E U Y C) (y : Y) (p : Pattern) : Prop where
  common : ∀ {x z}, m.Two y x z → m.parts (m.low.level y) none x z → m.Connected y p x z
  color : ∀ {x z}, m.Two y x z → ∀ d < m.low.level y, m.First d x z →
    m.cuts.name d (m.delta d x z) = m.low.color y

structure Resolved (m : Scene V E U Y C) (y : Y) (p : Pattern) : Prop where
  clean : m.Clean y p
  accurate : m.Accurate y p
  located : m.Located y p

def Below (m : Scene V E U Y C) (i : ℕ) :=
  ∀ y, m.low.level y < i → ∃ p, m.Resolved y p

theorem Below.le (a : m.Below i) (e : d ≤ i) : m.Below d :=
  fun y hy => a y (hy.trans_le e)

theorem Clean.touched {a : Bool} (h : m.Clean y p) (f : m.Free (m.low.level y) x)
    (g : (m.aux y p).hit a (m.T.side x)) : m.reads x y := by
  apply (Quad.perm_touch _ p _).mp
  by_contra e
  exact h _ f (Quad.joined e g)

theorem reads_hit (p : Pattern) (h : m.reads x y) : ∃ j, (m.aux y p).hit j (m.T.side x) :=
  Quad.Touch.some ((Quad.perm_touch _ p _).mpr h)

theorem Located.visible (a : m.Located y p) (h : m.Two y x z)
    (part : m.parts (m.low.level y) b x z) (ok : allow b (m.low.color y)) :
    m.Connected y p x z := by
  apply a.common h
  by_contra bad
  obtain ⟨d,lt,f⟩ := first_of_apart bad
  exact f.visible lt (by rw [a.color h d lt f]; exact ok) part

theorem Accurate.below {a : Bool} (r : m.Accurate y p) (h : m.Sound)
    (l : m.cuts.level A + m.low.level y < m.length)
    (ne : m.cuts.color A ≠ m.low.color y) :
    m.value A ((m.aux y p).start a) = m.value A ((m.aux y p).stop a) := by
  by_contra bad
  have paid := h.price l ne
  have eq := mt ((m.row y).perm_touch p (m.value A)).mp paid
  exact r _ l.le ne (Quad.joined eq (i := a) bad)

theorem Trivial.original (h : m.Trivial y) (choice : m.Permitted y p) : p = .base := by
  rcases choice with x|⟨_,_,_,_,_,a⟩
  · exact x.1
  by_contra ne
  exact h.none _ (a.other (Ne.symm ne))

end Scene
end GMP.Four
