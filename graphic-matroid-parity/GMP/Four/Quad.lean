import GMP.Four.Cuts

/-!
# Pairings of four terminal occurrences

The terms may repeat. A one-edge row uses a stationary second
pair. Repetition causes no change to the parity statements.
-/

namespace GMP.Four

variable {V E : Type} {x y z r s t : E} {u v w : V} {Q : V → Prop}

inductive Pattern where
  | base
  | across
  | reverse
  deriving DecidableEq

structure Quad (V : Type) where
  a : V
  b : V
  c : V
  d : V

namespace Quad

variable {q : Quad V} {f g : V → Bool} {p : Pattern} {i j : Bool}

def region (q : Quad V) (u : V) := u = q.a ∨ u = q.b ∨ u = q.c ∨ u = q.d

def perm (q : Quad V) : Pattern → Quad V
  | .base => q
  | .across => ⟨q.a,q.c,q.b,q.d⟩
  | .reverse => ⟨q.a,q.d,q.b,q.c⟩

def start (q : Quad V) (i : Bool) := if i then q.c else q.a
def stop (q : Quad V) (i : Bool) := if i then q.d else q.b

def hit (q : Quad V) (i : Bool) (f : V → Bool) :=
  Path f (q.start i) (q.stop i)

def Both (q : Quad V) (f : V → Bool) := ∀ i, q.hit i f

def parity (q : Quad V) (f : V → Bool) :=
  (f q.a ^^ f q.b) ^^ (f q.c ^^ f q.d)

def Touch (q : Quad V) (f : V → Bool) := q.parity f = true
def Split (q : Quad V) (f : V → Bool) (p : Pattern) :=
  Varies f q.region ∧ ∀ i, ¬ (q.perm p).hit i f

theorem perm_region (q : Quad V) (p : Pattern) : (q.perm p).region = q.region := by
  funext v
  cases p <;> simp only [region,perm] <;> grind

theorem start_in (q : Quad V) (i : Bool) : q.region (q.start i) := by
  cases i <;> simp [region,start]

theorem stop_in (q : Quad V) (i : Bool) : q.region (q.stop i) := by
  cases i <;> simp [region,stop]

theorem mem (h : q.region u) : ∃ i, u = q.start i ∨ u = q.stop i := by
  rcases h with l|l|l|l
  · exact ⟨false,.inl l⟩
  · exact ⟨false,.inr l⟩
  · exact ⟨true,.inl l⟩
  · exact ⟨true,.inr l⟩

theorem hit.varies (h : q.hit i f) : Varies f q.region :=
  ⟨_,q.start_in i,_,q.stop_in i,h⟩

theorem perm_touch (q : Quad V) (p : Pattern) (f : V → Bool) :
    (q.perm p).Touch f ↔ q.Touch f := by
  have h (a b c d : Bool) : ((a ^^ c) ^^ (b ^^ d)) = ((a ^^ b) ^^ (c ^^ d)) ∧
      ((a ^^ d) ^^ (b ^^ c)) = ((a ^^ b) ^^ (c ^^ d)) := by decide +revert
  cases p
  · rfl
  · simp only [Touch,parity,perm,(h (f q.a) (f q.b) (f q.c) (f q.d)).1]
  · simp only [Touch,parity,perm,(h (f q.a) (f q.b) (f q.c) (f q.d)).2]

theorem touch (q : Quad V) (f : V → Bool) :
    q.Touch f ↔ ¬ (q.hit false f ↔ q.hit true f) := by
  have h (a b c d : Bool) :
      ((a ^^ b) ^^ (c ^^ d)) = true ↔ ¬ (a ≠ b ↔ c ≠ d) := by decide +revert
  exact h _ _ _ _

theorem touch_at (q : Quad V) (i : Bool) (f : V → Bool) :
    q.Touch f ↔ ¬ (q.hit i f ↔ q.hit (!i) f) := by
  cases i
  · exact q.touch f
  · exact (q.touch f).trans (not_congr Iff.comm)

theorem joined (a : ¬ q.Touch f) (h : q.hit i f) : q.Both f := by
  have z := not_not.mp (mt (q.touch f).mpr a)
  intro j
  cases i <;> cases j <;> first | exact h | exact z.mp h | exact z.mpr h

theorem alt (a : q.Touch f) (h : q.hit i f) : ¬ q.hit (!i) f :=
  fun e => (q.touch_at i f).mp a (iff_of_true h e)

theorem Touch.some (a : q.Touch f) : ∃ i, q.hit i f := by
  by_contra! bad
  exact (q.touch f).mp a (iff_of_false (bad _) (bad _))

theorem Both.even (a : q.Both f) : ¬ q.Touch f :=
  fun e => (q.touch f).mp e (iff_of_true (a _) (a _))

end Quad
end GMP.Four
