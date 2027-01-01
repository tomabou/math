import FastLDMI.Execution.Steps.Live

/-! A local proof calculus for invariance of a dynamic scan cost under a
change of storage. For a conditional it requires equality of the actual
guard. For a tag inspection it also keeps the payload. -/

open LDMI
namespace FastLDMI.Steps
open Scan.Machine

variable {V K A B C : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {d : Axis V} {n m k : ℕ} {f : A → B} {g : A → C} {x y : A}

def Same (p : Scan.Machine.Code d K n f) (x y : A) := p.time x = p.time y

namespace Same
theorem atom (p : Scan.Machine.Atom V K f) : Same (Code.atom (d:=d) p) x y := rfl

theorem seq {h : B → C} {p : Code d K n f} {q : Code d K m h}
    (a : Same p x y) (b : Same q (f x) (f y)) : Same (p.seq q) x y := by
  unfold Same at *
  rw [Code.time,Code.time,a,b]

theorem pair {p : Code d K n f} {q : Code d K m g}
    (a : Same p x y) (b : Same q x y) : Same (p.pair q) x y := by
  unfold Same at *
  rw [Code.time,Code.time,a,b]

theorem cap {p : Code d K n f} {h : n ≤ m} (a : Same p x y) :
    Same (p.cap h) x y := by
  unfold Same
  rw [Code.time,Code.time]
  exact a

theorem cast {e : A → B} {p : Code d K n f} {h : ∀ a, f a = e a} (a : Same p x y) :
    Same (p.asFunction h) x y := by
  unfold Same
  rw [scan_cast,scan_cast]
  exact a

theorem branch {u : A → Bool} {e : A → B} {p : Code d K k u}
    {q : Code d K n f} {r : Code d K m e} (a : Same p x y)
    (b : Same q x y) (c : Same r x y) (h : u x = u y) : Same (p.branch q r) x y := by
  unfold Same at *
  simp only [Code.time,a,b,c,h]

theorem option {u : A → Option C} {e : A × C → B} {p : Code d K k u}
    {q : Code d K n f} {r : Code d K m e} (a : Same p x y)
    (b : Same q x y) (c : ∀ i, Same r (x,i) (y,i)) (h : u x = u y) :
    Same (p.option q r) x y := by
  unfold Same at *
  simp only [Code.time,a,b,c,h]

end Same
end FastLDMI.Steps
