import FastLDMI.Numeric.Code.Cost
import FastLDMI.Numeric.Code.Bands
import FastLDMI.Numeric.Money
import FastLDMI.ScalingUpper

/-!
# Objects and clocks of the numerical dispatcher

The dispatcher operates on a tree and one opaque physical state. The
physical interface exposes three table references as output fields:
the live bit mask, the optional size estimates and the width answer.
Certificates carried by the other views are used only in proofs.

A clock separates executed numerical operations from the times reported
by actual physical calls. Its total is their sum. Every loop or decision
uses a value taken from the same command that supplies its clock.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch

open Scaling Machine

variable {T V A B I K X : Type} {t m : ℕ}

/-- A returned value and the number of operations that produced it. -/
structure Value (A : Type) where
  out : A
  ticks : ℕ

def eval {f : A → B} (p : Prog f) (x : A) : Value B := ⟨f x,p.time x⟩

structure Clock where
  basic : ℕ
  physical : ℕ

namespace Clock

def total (t : Clock) := t.basic + t.physical

instance : Add Clock := ⟨fun u v => ⟨u.basic+v.basic,u.physical+v.physical⟩⟩

@[simp] theorem add_basic (u v : Clock) : (u+v).basic = u.basic+v.basic := rfl
@[simp] theorem add_physical (u v : Clock) : (u+v).physical = u.physical+v.physical := rfl

theorem total_add (u v : Clock) : (u+v).total = u.total+v.total := by
  simp only [total,add_basic,add_physical]
  omega

/-- One read or write per scalar or table reference. A decision reads
its tag and dispatches on it. -/
def fields (reads writes tests : ℕ) : Clock := ⟨reads+writes+2*tests,0⟩

def value (z : Value A) : Clock := ⟨z.ticks,0⟩

def arity : Request T V → ℕ
  | .reset | .watch | .batch | .maximum | .release | .sizes => 0
  | .consume _ | .prepare _ | .align _ => 1
  | .width _ _ _ => 3
  | .raise _ _ _ _ => 4

/-- Read the tree and physical references, the tag and each input.
Write the tag and inputs, both input pairs and the returned state.
One dispatch is made. The physical command runs for exactly p ticks. -/
def call (q : Request T V) (p : ℕ) : Clock :=
  ⟨(3+arity q)+(6+arity q)+2,p⟩

theorem call_le (q : Request T V) (p : ℕ) : (call q p).basic ≤ 19 := by
  cases q <;> simp [call,arity]

end Clock

structure Node (t m : ℕ) (X : Type) where
  tree : HeapTree t m
  raw : X

structure Engine (t m : ℕ) (I K X : Type) where
  views : Views (Fin t) (Fin m) I K X
  op : Operation (Fin t) (Fin m) X
  data : Data (Fin t) I
  n : ℕ
  Q : ℕ

/-- Parameters held fixed from the beginning of a price period. -/
structure Window where
  initial : ℕ
  zone : Zone

namespace Engine

variable (E : Engine t m I K X) (x : Node t m X)

def face := E.views.face x.raw

def live := (E.face x).chart.live

def snap := (E.face x).snap x.tree

def count := eval (Prog.count t) (E.live x)

def normalize := eval (Prog.normalization t m) (x.tree,E.live x)

def select := eval (Prog.selection t m) (x.tree,E.live x,E.data.M,E.views.size x.raw)

def classify (u : ℕ) := eval (Prog.makeZone E.n) (E.n,E.data.M,E.Q,u)

def staying (w : Window) (u : ℕ) := eval Prog.checkZone (w.zone,E.data.M,w.initial,u)

def window : Window := ⟨(E.count x).out,(E.classify (E.count x).out).out⟩

def call (q : Request (Fin t) (Fin m)) (y : X) (p : ℕ) :=
  E.op ((x.tree,q),x.raw) y p

/-- Numerical payload for a physical alignment. -/
def alignClock (p : ℕ) : Clock :=
  .fields 2 2 0 + .value (E.normalize x) + .call (.align (E.normalize x).out : Request (Fin t) (Fin m)) p

theorem count_eq : (E.count x).out = (E.live x).card := rfl

theorem norm_eq : (E.normalize x).out = x.tree.normalize (E.live x) (List.finRange m) := rfl

theorem select_eq : (E.select x).out = x.tree.selected (E.live x) E.data.M
    (E.views.size x.raw) := rfl

theorem window_eq (ht : t ≤ E.n) :
    E.window x = ⟨(E.live x).card, Zone.make E.n E.data.M E.Q (E.live x).card⟩ := by
  have le : (E.live x).card ≤ E.n :=
    (card_le_univ _).trans (by simpa using ht)
  exact congrArg (Window.mk _) (Zone.compute_eq le)

theorem functional (det : Deterministic E.op) {q y z p r}
    (h : E.call x q y p) (k : E.call x q z r) : y = z ∧ p = r := det h k

inductive Align : Node t m X → Node t m X → Clock → Prop where
  | go {x : Node t m X} {y p}
      (run : E.call x (.align (E.normalize x).out) y p) :
      Align x ⟨(E.normalize x).out,y⟩ (E.alignClock x p)

theorem Align.unique {E : Engine t m I K X} (det : Deterministic E.op)
    {x y z : Node t m X} {a b : Clock} (p : E.Align x y a) (q : E.Align x z b) :
    y = z ∧ a = b := by
  cases p with
  | go h =>
    cases q with
    | go k =>
      obtain ⟨rfl,rfl⟩ := E.functional _ det h k
      exact ⟨rfl,rfl⟩

variable [Fintype I] [DecidableEq I] [Field K]

structure Good (A : Mat (Axes (Fin t) I) K) (b : I → ℤ) : Prop where
  stored : E.views.ok x.tree x.raw
  valid : Valid A b x.tree (E.face x)

structure Normal (A : Mat (Axes (Fin t) I) K) (b : I → ℤ) : Prop
    extends E.Good x A b where
  positive : x.tree.Positive
  reduced : x.tree.Reduced (E.live x)

/-- Dimension assumptions and correctness of the used subroutines.
The input comparison and complexity parameters are kept separate. -/
structure System (A : Mat (Axes (Fin t) I) K) (b : I → ℤ) : Prop where
  logic : Laws E.data E.views E.op A b
  four : E.data.charge = 4
  layout : Layout E.data
  positive : 0 < E.n
  terms : t ≤ E.n
  storage : m ≤ 2*E.n
  pairs : Fintype.card I ≤ E.n
  cover : E.n ≤ E.data.M^2
  square : E.data.M^2 ≤ 4*E.n

variable {E x} {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

theorem Normal.ready (p : E.Normal x A b) (live : 0 < (E.live x).card) :
    x.tree.Ready (E.live x) :=
  ⟨p.valid.shape,p.valid.even,p.valid.odd,p.positive,p.reduced,live⟩

theorem System.align (s : E.System A b) (g : E.Good x A b) :
    ∃ y a, E.Align x y a ∧ E.Normal y A b ∧ E.face y = E.face x ∧
      x.tree.Normalized y.tree (E.live x) (List.finRange m) := by
  have all := fun i : Fin m => List.mem_finRange i
  obtain ⟨y,p,h,k,e⟩ := s.logic.align g.stored g.valid all
  have norm := Tree.normalized g.valid.shape g.valid.odd all
  refine ⟨_,_,.go h,⟨⟨k,?_⟩,norm.prune.positive,?_⟩,e,norm⟩
  · change Valid A b _ (E.views.face y)
    rw [e]
    exact g.valid.shift norm.kept
  · change (E.normalize x).out.Reduced (E.views.face y).chart.live
    rw [e]
    exact norm.reduced

end Engine
end FastLDMI.Numeric.Dispatch
