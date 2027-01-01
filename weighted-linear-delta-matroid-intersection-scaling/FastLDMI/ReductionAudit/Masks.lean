import FastLDMI.ReductionAudit.Scalars
import LDMI.SumCode

/-! # Pointwise propagation through the compiler's mask operations -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}
variable [Field K] [DecidableEq K] {m : Scale K ℚ}
variable {a b c i j k : ℕ} {x : A} {f : A → B} {g : B → C}
open LDMI.Prog

namespace OK

variable {J : Type} [DecidableEq I] {p₀ q₀ : A → Finset I}
    {p : Prog m a i p₀} {q : Prog m b j q₀} {v : Range m I}

theorem symm (d : OK L p x) (e : OK L q x) : OK L (p.symm v q) x := by
  unfold Prog.symm
  apply OK.fit
  apply OK.seq (d.pair e)
  exact OK.silent rfl

theorem disj [DecidableEq J] {w : Range m J} {z : Range m (I ⊕ J)}
    {r₀ : A → Finset J} {r : Prog m b j r₀} (d : OK L p x) (e : OK L r x) :
    OK L (p.disj r v w z) x := by
  unfold Prog.disj
  apply OK.fit
  apply OK.seq (d.pair e)
  exact OK.silent rfl

theorem card [Fintype I] (d : OK L p x) : OK L (p.card v) x := by
  unfold Prog.card
  apply OK.congr
  apply OK.fit
  apply OK.seq d
  exact OK.silent rfl

theorem collect [Fintype I] {s : A × I → Prop} [DecidablePred s]
    {t : Test m a i s} {ha : a < 3} (h : ∀ i, tested L t (x,i)) :
    OK L (t.collect v ha) x := by
  unfold Test.collect Test.mask
  apply OK.congr
  exact OK.act (OK.tab h) trivial

theorem neg {s : A → Prop} {t : Test m a i s} (h : tested L t x) :
    tested L t.neg x := OK.cond h (OK.silent rfl) (OK.silent rfl)

theorem eqN {u y : A → ℕ} {r : Prog m a i u} {t : Prog m b j y}
    (d : OK L r x) (e : OK L t x) : tested L (r.eqN t) x :=
  OK.act (d.pair e) trivial

theorem parity {u : A → ℕ} {r : Prog m a i u} (d : OK L r x) : OK L r.parity x :=
  OK.act d trivial

theorem pack {p : Prog m a i f} {t : Tag B C} (h : OK L p x) : OK L (p.pack t) x :=
  OK.act h trivial

end OK

end FastLDMI.ReductionAudit
