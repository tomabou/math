import FastLDMI.Audit.OverlaySteps.Loops

/-! Interpret HI scalar expressions on physical representations.
Decoding maps occur only in the two correctness obligations. -/

namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI

variable {T I R K A B C D U : Type} {z : Schedule T I R}
    [Field K] [DecidableEq K]
    {n m k : ℕ}
    {f : A → B} {g : A → C} {h : B → C} {p : A → Prop}

structure Format (A : Type) where
  rep : Type
  view : rep → A

namespace Format

abbrev direct (A : Type) : Format A := ⟨A,id⟩

abbrev bit : Format Prop := ⟨Bool,fun b => b = true⟩

abbrev matrix (U K : Type) : Format (Mat U K) := ⟨Overlay U K,Overlay.read⟩

abbrev marks (U : Type) [Fintype U] : Format (Finset U) :=
  ⟨U → Bool,fun b => Finset.univ.filter fun i => b i = true⟩

abbrev pair (a : Format A) (b : Format B) : Format (A × B) :=
  ⟨a.rep × b.rep,fun x => (a.view x.1,b.view x.2)⟩

end Format

structure Realize (a : Format A) (b : Format B) {f : A → B} {n : ℕ} (e : Cell z K f n) where
  run : a.rep → Log b.rep
  value : ∀ x, b.view (run x).value = f (a.view x)
  time : ∀ x, (run x).time = e.time (a.view x)

namespace Realize
open Format

variable {a : Format A} {b : Format B} {c : Format C}
    {e : Cell z K f n} {e' : Cell z K g m}

def cast {u : A → B} (P : Realize a b e) (eq : ∀ x, f x = u x) :
    Realize a b (e.cast eq) :=
  ⟨P.run,fun x => (P.value x).trans (eq _), fun x => by rw [Cell.time]; exact P.time x⟩

def cap (P : Realize a b e) (le : n ≤ m) : Realize a b (e.cap le) :=
  ⟨P.run,P.value,fun x => by rw [Cell.time]; exact P.time x⟩

def pair (P : Realize a b e) (Q : Realize a c e') : Realize a (b.pair c) (e.pair e') where
  run x :=
    let u := P.run x
    let v := Q.run x
    ⟨(u.value,v.value),u.tape ++ v.tape ++ [.write,.write]⟩
  value x := Prod.ext (P.value x) (Q.value x)
  time x := by
    rw [Cell.time,←P.time,←Q.time]
    simp [Log.time]; omega

def seq {s : Cell z K h m} (P : Realize a b e) (Q : Realize b c s) :
    Realize a c (e.seq s) where
  run x :=
    let u := P.run x
    let v := Q.run u.value
    ⟨v.value,u.tape ++ [.call] ++ v.tape⟩
  value x := (Q.value _).trans (congrArg h (P.value x))
  time x := by
    rw [Cell.time,←P.value,←P.time,←Q.time]
    simp [Log.time]; omega

def branch [DecidablePred p] {s : Cell z K p k} {u : A → B} {e₂ : Cell z K u m}
    (P : Realize a bit s) (Q : Realize a b e) (R : Realize a b e₂) :
    Realize a b (s.branch e e₂) where
  run x :=
    let w := P.run x
    let y := if (w.value : Bool) = true then Q.run x else R.run x
    ⟨y.value,w.tape ++ [.branch] ++ y.tape⟩
  value x := by
    change b.view (if (P.run x).value = true then Q.run x else R.run x).value = _
    have i : (P.run x).value = true ↔ p (a.view x) := Iff.of_eq (P.value x)
    by_cases y : p (a.view x) <;> simp only [i,y,if_true,if_false,Q.value,R.value]
  time x := by
    have i : (P.run x).value = true ↔ p (a.view x) := Iff.of_eq (P.value x)
    rw [Cell.time,←P.time,←Q.time,←R.time]
    by_cases y : p (a.view x) <;>
      simp only [i,y,if_true,if_false,Log.time,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]

def input (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K] (a : Format A) :
    Realize a a (Cell.input z K A) :=
  ⟨fun x => ⟨x,[.read]⟩,fun _ => rfl,fun _ => rfl⟩

def left (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K] (a : Format A) (b : Format B) :
    Realize (a.pair b) a (Cell.left z K A B) :=
  ⟨fun x => ⟨x.1,[.read]⟩,fun _ => rfl,fun _ => rfl⟩

def right (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K] (a : Format A) (b : Format B) :
    Realize (a.pair b) b (Cell.right z K A B) :=
  ⟨fun x => ⟨x.2,[.read]⟩,fun _ => rfl,fun _ => rfl⟩

def fst {s : A → B × C} {P : Cell z K s n} (Q : Realize a (b.pair c) P) :
    Realize a b P.fst := Q.seq (left z K b c)

def snd {s : A → B × C} {P : Cell z K s n} (Q : Realize a (b.pair c) P) :
    Realize a c P.snd := Q.seq (right z K b c)

end Realize
end FastLDMI.Audit.OverlaySteps
