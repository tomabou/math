import NR53.Fixed
import Lean.Elab.Tactic

/-! Syntax-directed construction of elementary Code derivations.
The tactic builds a proof from the NR53.Fixed closure lemmas. -/
set_option autoImplicit false
namespace NR15.Run
open NR53
variable {F X Y : Type} [Field F] [DecidableEq F]
    {a b : X → Bool} {n m : X → ℕ}

theorem inv (p : Fixed F a) : Fixed F (fun x => !a x) :=
  (p.branch (.bit false) (.bit true)).congr fun x => by cases a x <;> rfl
theorem both (p : Fixed F a) (q : Fixed F b) : Fixed F (fun x => a x && b x) :=
  (p.branch q (.bit false)).congr fun x => by cases a x <;> rfl
theorem either (p : Fixed F a) (q : Fixed F b) : Fixed F (fun x => a x || b x) :=
  (p.branch (.bit true) q).congr fun x => by cases a x <;> rfl

theorem le (p : Fixed F n) (q : Fixed F m) : Fixed F (fun x => decide (n x ≤ m x)) :=
  (inv (q.lt p)).congr fun x => by by_cases h : n x ≤ m x <;> simp only [h,show (m x < n x) = _ from propext lt_iff_not_ge] <;> simp

theorem same (p : Fixed F a) (q : Fixed F b) : Fixed F (fun x => decide (a x = b x)) :=
  (p.branch q (inv q)).congr fun x => by cases a x <;> cases b x <;> rfl

theorem fieldEq {a b : X → F} (p : Fixed F a) (q : Fixed F b) :
    Fixed F (fun x => decide (a x = b x)) :=
  (p.sub q).isZero.congr fun _ => by simp [sub_eq_zero]

theorem intEq {a b : X → ℤ} (p : Fixed F a) (q : Fixed F b) :
    Fixed F (fun x => decide (a x = b x)) :=
  (both (p.le q) (q.le p)).congr fun x => by
    by_cases u : a x ≤ b x <;> by_cases v : b x ≤ a x
    · simp [le_antisymm u v]
    all_goals simp [u,v,show a x ≠ b x by omega]

theorem neg {p : X → Prop} [DecidablePred p] (q : Fixed F (fun x => decide (p x))) :
    Fixed F (fun x => decide (¬p x)) :=
  (inv q).congr fun _ => by simp

theorem smaller (p : Fixed F n) (q : Fixed F m) : Fixed F (fun x => min (n x) (m x)) :=
  ((le p q).branch p q).congr fun _ => by simp [min_def]

theorem larger (p : Fixed F n) (q : Fixed F m) : Fixed F (fun x => max (n x) (m x)) :=
  ((le p q).branch q p).congr fun _ => by simp [max_def]

theorem opposite {a : X → F} (p : Fixed F a) : Fixed F (fun x => -a x) :=
  ((Fixed.lit 0).sub p).congr fun _ => zero_sub _

theorem oppositeInt {a : X → ℤ} (p : Fixed F a) : Fixed F (fun x => -a x) :=
  ((Fixed.int 0).minus p).congr fun _ => zero_sub _

theorem alternative {f g : X → Y} {p : X → Prop} [DecidablePred p]
    (d : Fixed F (fun x => decide (p x))) (a : Fixed F f) (b : Fixed F g) :
    Fixed F (fun x => if p x then f x else g x) := .by_test d a b

end NR15.Run
