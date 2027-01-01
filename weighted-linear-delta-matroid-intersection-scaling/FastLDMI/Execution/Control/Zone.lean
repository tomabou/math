import FastLDMI.Execution.Control.Primitives
import FastLDMI.Numeric.Code.Bands

/-! The dyadic floor and span procedures are scalar loops. Their guards inspect a doubling or a product of three bounded lengths. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

variable {f g : A → ℕ} {p : Prog f} {q : Prog g} {x : A}

theorem floor_safe (pos : 0 < n) (hb : 2*n ≤ b) (u : Safe b p x) (le : f x ≤ n) :
    Safe b (Prog.doubling n p) x := by
  have a : 2 ≤ b := by omega
  apply Safe.forward (ok:=fun y => y ≤ n) (by omega) (Safe.low (by omega)) pos
  intro y i hy
  have v := (Safe.low (x:=((x,i),y)) (h:=by decide) a).times Safe.right a
    (show y ≤ b by omega) (show 2*y ≤ b by omega)
  constructor
  · apply Safe.branch
    · exact v.le (Safe.lift (Safe.lift u)) (show 2*y ≤ b by omega) (le.trans (by omega))
    · exact fun _ => v
    · exact fun _ => Safe.right
  · change (if 2*y ≤ f x then 2*y else y) ≤ n
    split <;> omega

theorem span_safe (pos : 0 < n) (hb : n*(n*n) ≤ b) (u : Safe b p x) (e : f x ≤ n)
    (v : Safe b q x) (t : 0 < g x) (s : g x ≤ n) :
    Safe b (Prog.increments n p q) x := by
  have sq := (Nat.le_mul_of_pos_left (n*n) pos).trans hb
  have nb := (Nat.le_mul_self n).trans sq
  have z := (Nat.mul_le_mul s s).trans sq
  have r := v.times v (s.trans nb) (s.trans nb) z
  apply Safe.forward (ok:=fun y => y ≤ n) nb (Safe.low (by omega)) pos
  intro y i hy
  have a := (Nat.mul_le_mul hy (Nat.mul_le_mul s s)).trans hb
  have w := Nat.le_mul_of_pos_right y (Nat.mul_pos t t)
  constructor
  · apply Safe.branch
    · exact (Safe.right.times (Safe.lift (Safe.lift r)) (hy.trans nb) z a).lt
        (Safe.lift (Safe.lift u)) a (e.trans nb)
    · intro small
      change y*(g x*g x) < f x at small
      exact Safe.right.plus (Safe.low (by omega)) (show y+1 ≤ b by omega)
    · exact fun _ => Safe.right
  · change (if y*(g x*g x) < f x then y+1 else y) ≤ n
    split <;> omega

theorem floor_upper (h : 0 < n) (l : t ≤ n) : Zone.doubling n t ≤ n := by
  rw [Zone.doubling_eq l]
  by_cases ht : t = 0
  · subst t
    simpa [Zone.floor] using h
  exact (Zone.floor_le (Nat.pos_of_ne_zero ht)).trans l

end FastLDMI.Steps.Arithmetic
