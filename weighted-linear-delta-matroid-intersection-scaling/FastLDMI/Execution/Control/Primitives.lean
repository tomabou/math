import FastLDMI.Execution.Control.Composition

/-! Reference operations are transparent. The inequalities required for each numerical primitive cover both operands and the result. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

namespace Safe
variable {x : A}

theorem atom {f : A → B} {a : Atom f} (h : ∀ y ∈ arguments a x, y ≤ b) :
    Safe b (Prog.atom a) x := within_mark _ h

theorem copy : Safe b Prog.copy x := atom (by simp [arguments])
theorem left {z : A × B} : Safe b Prog.left z := atom (by simp [arguments])
theorem right {z : A × B} : Safe b Prog.right z := atom (by simp [arguments])
theorem low {i : ℕ} {h : i ≤ 256} (v : i ≤ b) : Safe b (Prog.low i h) x :=
  atom (by simp [arguments,v])
theorem flag {a : Bool} : Safe b (Prog.flag a) x := atom (by simp [arguments])
theorem none : Safe b (Prog.none (B:=B)) x := atom (by simp [arguments])

theorem some {f : A → B} {p : Prog f} (u : Safe b p x) : Safe b p.some x :=
  u.seq (atom (by simp [arguments]))
theorem fst {f : A → B × C} {p : Prog f} (u : Safe b p x) : Safe b p.fst x := u.seq left
theorem snd {f : A → B × C} {p : Prog f} (u : Safe b p x) : Safe b p.snd x := u.seq right
theorem lift {f : A → B} {p : Prog f} {z : A × C} (u : Safe b p z.1) :
    Safe b p.lift z := left.seq u

variable {f g : A → ℕ} {p : Prog f} {q : Prog g}

theorem plus (u : Safe b p x) (v : Safe b q x) (r : f x + g x ≤ b) :
    Safe b (p.plus q) x :=
  (u.pair v).seq (atom (by simp [arguments];omega))

theorem minus (u : Safe b p x) (v : Safe b q x) (r : f x ≤ b) (s : g x ≤ b) :
    Safe b (p.minus q) x :=
  (u.pair v).seq (atom (by simp [arguments];omega))

theorem times (u : Safe b p x) (v : Safe b q x)
    (r : f x ≤ b) (s : g x ≤ b) (t : f x * g x ≤ b) :
    Safe b (p.times q) x :=
  (u.pair v).seq (atom (by simp [arguments,r,s,t]))

theorem lt (u : Safe b p x) (v : Safe b q x) (r : f x ≤ b) (s : g x ≤ b) :
    Safe b (p.lt q) x := (u.pair v).seq (atom (by simp [arguments,r,s]))

theorem le (u : Safe b p x) (v : Safe b q x) (r : f x ≤ b) (s : g x ≤ b) :
    Safe b (p.le q) x := (u.pair v).seq (atom (by simp [arguments,r,s]))

theorem natEq (u : Safe b p x) (v : Safe b q x) (r : f x ≤ b) (s : g x ≤ b) :
    Safe b (Prog.eq .nat p q) x :=
  (u.pair v).seq (atom (by simp [arguments,equalArgs,r,s]))

theorem boolEq {f g : A → Bool} {p : Prog f} {q : Prog g}
    (u : Safe b p x) (v : Safe b q x) :
    Safe b (Prog.eq .bool p q) x :=
  (u.pair v).seq (atom (by simp [arguments,equalArgs]))

theorem both {f g : A → Prop} [DecidablePred f] [DecidablePred g]
    {p : Prog (fun y => decide (f y))} {q : Prog (fun y => decide (g y))}
    (u : Safe b p x) (v : Safe b q x) :
    Safe b (Prog.both p q) x := by
  apply Safe.cast
  exact (u.pair v).seq (atom (by simp [arguments]))

theorem either {f g : A → Prop} [DecidablePred f] [DecidablePred g]
    {p : Prog (fun y => decide (f y))} {q : Prog (fun y => decide (g y))}
    (u : Safe b p x) (v : Safe b q x) :
    Safe b (Prog.either p q) x := by
  apply Safe.cast
  exact (u.pair v).seq (atom (by simp [arguments]))

end Safe

end FastLDMI.Steps.Arithmetic
