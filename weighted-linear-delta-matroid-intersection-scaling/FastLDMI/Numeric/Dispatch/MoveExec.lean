import FastLDMI.Numeric.Dispatch.Search

/-!
# Executing physical width trials and numerical moves

The upper range issues no width trial. In the middle range the cache is
prepared first. In the smallest range the trial is uncapped. A separate
path implements simultaneous individual increments and requests maximum
unmarked consumption before the next normalization.
-/

namespace FastLDMI.Numeric.Dispatch.Engine

open Machine

variable {I K X : Type} {t m : ℕ} (E : Engine t m I K X)
  (x : Node t m X) (P : Mask m) (ind : Bool) (c : Option ℕ) (d : Fin m → ℕ)

abbrev Cmd (t m : ℕ) := Request (Fin t) (Fin m)
abbrev Arrows (t m : ℕ) (X : Type) := Node t m X → Node t m X → Clock → Prop
abbrev TrialArrows (t m : ℕ) (X : Type) :=
  Node t m X → Node t m X → (Fin m → ℕ) → Clock → Prop

def limits := eval (Prog.ceilings t m) (x.tree,c)
def results := eval (Prog.move t m) (x.tree,d)

def askCommand : Cmd t m := .width P ind (limits x c).out
def upCommand : Cmd t m := .raise P ind d (results x d).out.2

def askClock (p : ℕ) : Clock :=
  Clock.fields 3 2 0 + Clock.value (limits x c) + Clock.call (askCommand x P ind c) p

def upClock (p : ℕ) : Clock :=
  Clock.fields 4 2 0 + Clock.value (results x d) + Clock.call (upCommand x P ind d) p

inductive Ask (P : Mask m) (ind : Bool) (c : Option ℕ) : TrialArrows t m X where
  | go {x y p} (run : E.call x (askCommand x P ind c) y p) :
      Ask P ind c x ⟨x.tree,y⟩ (E.views.answer y) (askClock x P ind c p)

inductive Up (P : Mask m) (ind : Bool) (d : Fin m → ℕ) : Arrows t m X where
  | go {x y p} (run : E.call x (upCommand x P ind d) y p) :
      Up P ind d x ⟨(results x d).out.1,y⟩ (upClock x P ind d p)

inductive Trial (z : Zone) (P : Mask m) : TrialArrows t m X where
  | unit (x) (top : z.high = true) :
      Trial z P x x (eval (Prog.unitStep m) P).out
        (Clock.fields 2 1 1 + Clock.value (eval (Prog.unitStep m) P))
  | small {x y d a} (low : z.high = false) (cap : z.cap = none)
      (test : E.Ask P false none x y d a) :
      Trial z P x y d (Clock.fields 3 1 2 + a)
  | medium {x v p L y d a} (low : z.high = false) (cap : z.cap = some L)
      (prepare : E.call x (.prepare L) v p)
      (test : E.Ask P false (some L) ⟨x.tree,v⟩ y d a) :
      Trial z P x y d (Clock.fields 3 1 2 + Clock.call (.prepare L : Cmd t m) p + a)

inductive Common (z : Zone) (P : Mask m) : Arrows t m X where
  | go {x u v y d a b c}
      (test : E.Trial z P x u d a) (up : E.Up P false d u v b)
      (align : E.Align v y c) : Common z P x y (a+b+c)

/-- The step is outside the marked observation period. -/
inductive Individual (P : Mask m) : Arrows t m X where
  | go {x u v y d a b p w c}
      (test : E.Ask P true none x u d a) (up : E.Up P true d u v b)
      (maximum : E.call v .maximum w p)
      (align : E.Align ⟨v.tree,w⟩ y c) :
      Individual P x y (a+b+Clock.call (.maximum : Cmd t m) p+c)

variable {E x P ind c d} {z : Zone} {y u : Node t m X} {a b : Clock} {e : Fin m → ℕ}

theorem Ask.unique (det : Deterministic E.op)
    (p : E.Ask P ind c x y d a) (q : E.Ask P ind c x u e b) :
    y = u ∧ d = e ∧ a = b := by
  cases p with
  | go h =>
    cases q with
    | go k =>
      obtain ⟨rfl,rfl⟩ := E.functional _ det h k
      exact ⟨rfl,rfl,rfl⟩

theorem Up.unique (det : Deterministic E.op)
    (p : E.Up P ind d x y a) (q : E.Up P ind d x u b) :
    y = u ∧ a = b := by
  cases p with
  | go h =>
    cases q with
    | go k =>
      obtain ⟨rfl,rfl⟩ := E.functional _ det h k
      exact ⟨rfl,rfl⟩

theorem Trial.unique (det : Deterministic E.op)
    (p : E.Trial z P x y d a) (q : E.Trial z P x u e b) :
    y = u ∧ d = e ∧ a = b := by
  cases p with
  | unit _ top =>
    cases q with
    | unit => exact ⟨rfl,rfl,rfl⟩
    | small low | medium low => simp [top] at low
  | small low no h =>
    cases q with
    | unit _ top => simp [top] at low
    | medium _ cap => simp [no] at cap
    | small _ _ k =>
      obtain ⟨rfl,rfl,rfl⟩ := h.unique det k
      exact ⟨rfl,rfl,rfl⟩
  | medium low cap h j =>
    cases q with
    | unit _ top => simp [top] at low
    | small _ no => simp [no] at cap
    | medium _ alt k l =>
      have eq := Option.some.inj (cap.symm.trans alt)
      subst_vars
      obtain ⟨rfl,rfl⟩ := E.functional _ det h k
      obtain ⟨rfl,rfl,rfl⟩ := j.unique det l
      exact ⟨rfl,rfl,rfl⟩

theorem Common.unique (det : Deterministic E.op)
    (p : E.Common z P x y a) (q : E.Common z P x u b) : y = u ∧ a = b := by
  cases p with
  | go h j k =>
    cases q with
    | go l r s =>
      obtain ⟨rfl,rfl,rfl⟩ := h.unique det l
      obtain ⟨rfl,rfl⟩ := j.unique det r
      obtain ⟨rfl,rfl⟩ := k.unique det s
      exact ⟨rfl,rfl⟩

theorem Individual.unique (det : Deterministic E.op)
    (p : E.Individual P x y a) (q : E.Individual P x u b) : y = u ∧ a = b := by
  cases p with
  | go h j k g =>
    cases q with
    | go l r s f =>
      obtain ⟨rfl,rfl,rfl⟩ := h.unique det l
      obtain ⟨rfl,rfl⟩ := j.unique det r
      obtain ⟨rfl,rfl⟩ := E.functional _ det k s
      obtain ⟨rfl,rfl⟩ := g.unique det f
      exact ⟨rfl,rfl⟩

end FastLDMI.Numeric.Dispatch.Engine
