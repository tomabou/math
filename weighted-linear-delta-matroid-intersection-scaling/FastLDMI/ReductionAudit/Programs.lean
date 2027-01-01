import FastLDMI.ReductionAudit.Quiet
import LDMI.Words
import Mathlib.Algebra.Field.Rat

/-! # Propagate the check through the source compiler -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}
variable [Field K] [DecidableEq K] {m : Scale K ℚ}
variable {a b c i j k : ℕ} {x : A} {f : A → B} {g : B → C}
open LDMI.Prog

def OK (L : ℕ) (p : Prog m a i f) (x : A) := Safe L p.code x

def tested {s : A → Prop} (L : ℕ) (t : Test m c k s) (x : A) :=
  OK L t.prog x

namespace OK

theorem silent {p : Prog m a i f} (h : quiet p.form = true) : OK L p x :=
  ReductionAudit.silent (p.control_eq ▸ h : quiet p.code.control = true)

theorem primitive {e : Atom (arithmetic K ℚ) f}
    (h : permitted L e x) : OK L (prim m e) x :=
  ReductionAudit.primitive h

theorem arg (m : Scale K ℚ) (x : A) : OK L (Prog.arg m A) x :=
  silent rfl

theorem fit {p : Prog m a i f} {ha : a ≤ b} {hi : i ≤ j}
    (h : OK L p x) : OK L (p.fit b j ha hi) x := h

theorem congr {p : Prog m a i f} {f' : A → B} {e : ∀ x, f x = f' x}
    (h : OK L p x) : OK L (p.congr e) x := by
  have z : f = f' := funext e
  cases z
  exact h

theorem pair {u : A → C} {p : Prog m a i f} {q : Prog m b j u}
    (h : OK L p x) (k : OK L q x) : OK L (p.pair q) x :=
  Safe.pair h k

theorem seq {p : Prog m a i f} {q : Prog m b j g}
    (h : OK L p x) (k : OK L q (f x)) : OK L (p.seq q) x :=
  Safe.seq h k

theorem act {p : Prog m a i f} {e : Atom (arithmetic K ℚ) g}
    (h : OK L p x) (k : permitted L e (f x)) : OK L (p.act e) x :=
  Safe.seq h (ReductionAudit.primitive k)

theorem put {u : A × B → C} {p : Prog m a i f} {q : Prog m b j u}
    (h : OK L p x) (k : OK L q (x,f x)) : OK L (p.put q) x :=
  Safe.seq (Safe.pair (arg m x) h) k

theorem cond {c₀ : A → Bool} {u : A → B} {t : Prog m c k c₀}
    {p : Prog m a i f} {q : Prog m b j u}
    (d : OK L t x) (h : OK L p x) (w : OK L q x) : OK L (t.cond p q) x :=
  Safe.cond d h w

theorem ite {s : A → Prop} [DecidablePred s] {u : A → B} {t : Test m c k s}
    {p : Prog m a i f} {q : Prog m b j u}
    (d : tested L t x) (h : OK L p x) (w : OK L q x) : OK L (t.ite p q) x :=
  OK.congr (cond d h w)

theorem casesOpt {c₀ : A → Option C} {u : A × C → B} {t : Prog m c k c₀}
    {p : Prog m a i f} {q : Prog m b j u}
    (d : OK L t x) (h : OK L p x) (w : ∀ i, OK L q (x,i)) :
    OK L (t.casesOpt p q) x :=
  Safe.casesOpt d h w

theorem tab {u : A × I → B} {p : Prog m a i u} {v : Range m I} {ha : a < 3}
    (d : ∀ i, OK L p (x,i)) : OK L (p.tab v ha) x :=
  Safe.tab d

end OK

end FastLDMI.ReductionAudit
