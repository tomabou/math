import FastLDMI.ReductionAudit.Programs
import FastLDMI.ReductionAudit.Integral
import LDMI.Scalars

/-! # The weight instructions occurring in the compiler -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}
variable [Field K] [DecidableEq K] {m : Scale K ℚ}
variable {a b c i j k : ℕ} {x : A} {f : A → B} {g : B → C}
open LDMI.Prog

namespace OK
variable {u v : A → ℚ} {p : Prog m a i u} {q : Prog m b j v}

theorem nil (m : Scale K ℚ) (x : A) : OK L (Prog.nil m A) x :=
  OK.primitive Fits.zero

theorem plus (d : OK L p x) (e : OK L q x) (h : Fits L (u x)) (k : Fits L (v x))
    (r : Fits L (u x + v x)) : OK L (p.plus q) x :=
  (d.pair e).act ⟨h,k,r⟩

theorem plus_of {U V : ℕ} (d : OK L p x) (e : OK L q x)
    (h : Fits U (u x)) (k : Fits V (v x)) (b : U+V ≤ L) : OK L (p.plus q) x :=
  d.plus e (h.grow (by omega)) (k.grow (by omega)) (h.add_le k b)

theorem minus (d : OK L p x) (e : OK L q x) (h : Fits L (u x)) (k : Fits L (v x))
    (r : Fits L (u x - v x)) : OK L (p.minus q) x :=
  (d.pair e).act ⟨h,k,r⟩

theorem opp (d : OK L p x) (h : Fits L (u x)) : OK L p.opp x := by
  unfold Prog.opp
  apply OK.congr
  apply OK.fit
  exact (nil m x).minus d Fits.zero h (by rw [zero_sub]; exact h.neg)

theorem less (d : OK L p x) (e : OK L q x) (h : Fits L (u x)) (k : Fits L (v x)) :
    tested L (p.ltW q) x := by
  have w : OK L ((q.pair p).act .le) x := (e.pair d).act ⟨k,h⟩
  exact OK.cond w (OK.silent rfl) (OK.silent rfl)

end OK

end FastLDMI.ReductionAudit
