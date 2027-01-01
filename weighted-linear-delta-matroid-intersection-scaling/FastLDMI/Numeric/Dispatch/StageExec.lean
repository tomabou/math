import FastLDMI.Numeric.Dispatch.MoveExec

/-!
# One dispatcher stage

The decision after a search inspects the old and new live counts. A
successful lower-range search schedules another attempt with no price
change. The size and color computations are called only when needed.
The individual case returns a set of positions for processing outside
the observation period.
-/

namespace FastLDMI.Numeric.Dispatch

open Machine

inductive Choice where
  | cut
  | retry
  | choose
  deriving DecidableEq

inductive Route (m : ℕ) where
  | cut
  | again
  | special (P : Mask m)
  deriving DecidableEq

namespace Engine

variable {I K X : Type} {t m : ℕ} (E : Engine t m I K X)

def retryCode :=
  Prog.both (Prog.eq .bool (Prog.left (A:=Bool) (B:=ℕ × ℕ)) (Prog.flag false))
    (Prog.lt Prog.right.snd Prog.right.fst)

def next (w : Window) (x y : Node t m X) : Value Choice :=
  let old := E.count x
  let now := E.count y
  let stay := E.staying w now.out
  let cost := old.ticks + now.ticks + stay.ticks + 10
  if stay.out then
    let test := eval retryCode (w.zone.high,old.out,now.out)
    ⟨if test.out then .retry else .choose,cost+test.ticks+7⟩
  else ⟨.cut,cost⟩

/-- Count arguments use two mask references. The zone check packs four
inputs into three pairs. Reading the result and branching costs two.
The retry test packs three inputs into two pairs and branches once. -/
theorem next_eq (w : Window) (x y : Node t m X) :
    (E.next w x y).out =
      if w.zone.stay E.data.M w.initial (E.live y).card then
        if w.zone.high = false ∧ (E.live y).card < (E.live x).card then .retry else .choose
      else .cut := by
  unfold next
  change (if decide (w.zone.stay E.data.M w.initial (E.live y).card) then
    Value.mk (if decide (w.zone.high = false ∧ (E.live y).card < (E.live x).card)
      then Choice.retry else .choose) _ else Value.mk Choice.cut _).out = _
  split <;> simp_all

def selectionClock (x : Node t m X) (p : ℕ) :=
  Clock.call (.sizes : Cmd t m) p + Clock.fields 4 6 1 + Clock.value (E.select x)

/-- The result of evaluating the four numerical rules, stored with the
current tree and cache. -/
inductive Pick (z : Zone) : Node t m X → Node t m X → Route m → Clock → Prop where
  | special {x v p}
      (sizes : E.call x .sizes v p)
      (tag : (E.select ⟨x.tree,v⟩).out.1 = .individual) :
      Pick z x ⟨x.tree,v⟩ (.special (E.select ⟨x.tree,v⟩).out.2)
        (E.selectionClock ⟨x.tree,v⟩ p)
  | common {x v p y a}
      (sizes : E.call x .sizes v p)
      (tag : (E.select ⟨x.tree,v⟩).out.1 ≠ .individual)
      (run : E.Common z (E.select ⟨x.tree,v⟩).out.2 ⟨x.tree,v⟩ y a) :
      Pick z x y .again (E.selectionClock ⟨x.tree,v⟩ p + a)

inductive After (z : Zone) (x : Node t m X) : Choice → Node t m X → Route m → Clock → Prop where
  | cut : After z x .cut x .cut (Clock.fields 1 1 0)
  | retry : After z x .retry x .again (Clock.fields 1 1 0)
  | choose {y r a} (run : E.Pick z x y r a) : After z x .choose y r a

inductive Stage (w : Window) : Node t m X → Node t m X → Route m → Clock → Prop where
  | go {x v y r a c}
      (search : E.Search w.zone x v a)
      (after : E.After w.zone v (E.next w x v).out y r c) :
      Stage w x y r (a + Clock.value (E.next w x v) + c)

variable {E} {x y u : Node t m X} {z : Zone} {w : Window}
  {r l : Route m} {a c : Clock}

theorem Pick.unique (det : Deterministic E.op) (p : E.Pick z x y r a) (q : E.Pick z x u l c) :
    y = u ∧ r = l ∧ a = c := by
  cases p with
  | special h k =>
    cases q with
    | special g j =>
      obtain ⟨rfl,rfl⟩ := E.functional _ det h g
      exact ⟨rfl,rfl,rfl⟩
    | common g j _ =>
      obtain ⟨rfl,rfl⟩ := E.functional _ det h g
      exact False.elim (j k)
  | common h k r =>
    cases q with
    | special g j =>
      obtain ⟨rfl,rfl⟩ := E.functional _ det h g
      exact False.elim (k j)
    | common g j s =>
      obtain ⟨rfl,rfl⟩ := E.functional _ det h g
      obtain ⟨rfl,rfl⟩ := r.unique det s
      exact ⟨rfl,rfl,rfl⟩

theorem After.unique {i : Choice} (det : Deterministic E.op)
    (p : E.After z x i y r a) (q : E.After z x i u l c) :
    y = u ∧ r = l ∧ a = c := by
  cases p with
  | cut | retry => cases q; exact ⟨rfl,rfl,rfl⟩
  | choose h =>
    cases q with
    | choose k => exact h.unique det k

theorem Stage.unique (det : Deterministic E.op)
    (p : E.Stage w x y r a) (q : E.Stage w x u l c) :
    y = u ∧ r = l ∧ a = c := by
  cases p with
  | go h j =>
    cases q with
    | go k g =>
      obtain ⟨rfl,rfl⟩ := h.unique det k
      obtain ⟨rfl,rfl,rfl⟩ := j.unique det g
      exact ⟨rfl,rfl,rfl⟩

end Engine
end FastLDMI.Numeric.Dispatch
