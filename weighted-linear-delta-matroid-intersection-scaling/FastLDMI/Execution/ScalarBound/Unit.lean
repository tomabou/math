import FastLDMI.Execution.ScalarBound.Code

/-! # Safety conditions for every elementary scalar and array operation -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

namespace Safe

variable {x : A} {f g : A → Int} {u : Code f} {v : Code g}

theorem src : Safe m b (Code.src A) x :=
  cons.mpr ⟨trivial,empty⟩

theorem left {y : A × B} : Safe m b (.atom .left) y :=
  cons.mpr ⟨trivial,empty⟩

theorem right {y : A × B} : Safe m b (.atom .right) y :=
  cons.mpr ⟨trivial,empty⟩

theorem l {f : A → B × C} {p : Code f} (h : Safe m b p x) :
    Safe m b p.l x := h.seq left

theorem r {f : A → B × C} {p : Code f} (h : Safe m b p x) :
    Safe m b p.r x := h.seq right

theorem num {j : Nat} {h : j ≤ 256} : Safe m b (Code.num j h) x :=
  cons.mpr ⟨h,empty⟩

theorem fetch {f : A → Fin m → B} {p : Code f} {g : A → Fin m} {q : Code g}
    (a : Safe m b p x) (c : Safe m b q x) :
    Safe m b (p.fetch q) x :=
  (a.pair c).seq (cons.mpr ⟨⟨rfl,(g x).isLt⟩,empty⟩)

theorem add (a : Safe m b u x) (c : Safe m b v x)
    (d : binary b (f x) (g x) (f x + g x)) :
    Safe m b (u.add v) x :=
  (a.pair c).seq (cons.mpr ⟨d,empty⟩)

theorem sub (a : Safe m b u x) (c : Safe m b v x)
    (d : binary b (f x) (g x) (f x - g x)) :
    Safe m b (u.sub v) x :=
  (a.pair c).seq (cons.mpr ⟨d,empty⟩)

theorem mul (a : Safe m b u x) (c : Safe m b v x)
    (d : binary b (f x) (g x) (f x * g x)) :
    Safe m b (u.mul v) x :=
  (a.pair c).seq (cons.mpr ⟨d,empty⟩)

theorem less (a : Safe m b u x) (c : Safe m b v x)
    (d : small b (f x) ∧ small b (g x)) :
    Safe m b (u.less v) x :=
  (a.pair c).seq (cons.mpr ⟨d,empty⟩)

theorem le (a : Safe m b u x) (c : Safe m b v x)
    (d : small b (f x) ∧ small b (g x)) :
    Safe m b (u.le v) x :=
  (a.pair c).seq (cons.mpr ⟨d,empty⟩)

theorem half (a : Safe m b u x) (d : small b (f x) ∧ small b (f x / 2)) :
    Safe m b (.seq u (.atom .half)) x :=
  a.seq (cons.mpr ⟨d,empty⟩)

theorem neg {p : A → Bool} {s : Code p} (a : Safe m b s x) :
    Safe m b (.seq s (.atom .not)) x :=
  a.seq (cons.mpr ⟨trivial,empty⟩)

theorem both {p q : A → Bool} {s : Code p} {t : Code q}
    (a : Safe m b s x) (c : Safe m b t x) :
    Safe m b (.seq (.pair s t) (.atom .and)) x :=
  (a.pair c).seq (cons.mpr ⟨trivial,empty⟩)

end Safe

end FastLDMI.Scaling.ScalarBound

