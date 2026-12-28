import GMP.Local.Descent
import GMP.Panels.Decode

/-!
# Two-coordinate formula and its transpose

The first map sends the original part of a solution to a vector
with the correct pairing against the requested label. The transpose
is the representation used by an algorithm.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

noncomputable def lastPart (A : SignalSpace n m) : Focus n m → SignalSpace n m
  | none => 0
  | some (x,E) => A x • E

noncomputable def substitute (i : ℕ) (Q : UMP.Selection m) (y : Node n m) (R : Focus n m)
    (A : SignalSpace n m) : SignalSpace n m :=
  A y • h.beta i Q + lastPart (A + A y • h.beta i Q) R

theorem final_term (z : Node n m) {R : Focus n m} (factor : h.Factor j Q f R)
    (C : SignalSpace n m) :
    h.gauge z (lastPart (h.majorPart C) R) = h.applyFocus z C R := by
  cases R with
  | none => simp [lastPart,gauge,applyFocus]
  | some p =>
    obtain ⟨x,E⟩ := p
    have real : h.major x := by
      obtain ⟨p,_,b,rfl⟩ := h.original_iff.mp (h.factor_input factor).1
      trivial
    rw [lastPart,h.gauge_scale,majorPart,ite_eq_left real,applyFocus]

theorem normalized_part (i : ℕ) (Q : UMP.Selection m) (C : SignalSpace n m) (b : Bit) :
    h.majorPart (h.normalizeAt i Q C b) = h.majorPart C + b • h.beta i Q := by
  funext x
  simp only [majorPart,normalize_eq,Pi.add_apply,Pi.smul_apply,beta,smul_eq_mul]
  split <;> simp

theorem short_gauge (run : Change.Lineage G.matrix s t h.code)
    (lit : h.Illuminated Q) (hi : h.family.keep k i)
    (path : h.Ending i Q z j) (high : h.target i Q < h.level z)
    (read : h.Readable i Q y) {R : Focus n m} (factor : h.Factor j Q (h.level z) R)
    (v : h.Legal i Q (h.level z) C) :
    h.gauge z (h.majorPart C) = h.gauge z (h.substitute i Q y R (h.majorPart C)) := by
  have ok := h.adjusted_at hi read high v
  have a := h.at_junction run lit ok path factor
  rw [h.amount_major run z ok.legal.inside ok.legal.killed,← h.final_term z factor,
    h.normalized_part,h.gauge_add] at a
  rw [substitute,show h.majorPart C y = C y from ite_eq_left read.real,h.gauge_add,← a]
  rw [← add_assoc,add_comm _ (h.gauge z (h.majorPart C)),add_assoc,CharTwo.add_self_eq_zero,add_zero]

end GMP.Panels.FrozenChart
