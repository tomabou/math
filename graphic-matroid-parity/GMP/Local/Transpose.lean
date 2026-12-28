import GMP.Local.Shorten

/-!
# Original-coordinate implementation of the shortened functional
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

theorem test_atom (x : Node n m) (C : SignalSpace n m) : atom x ⬝ᵥ C = C x := by
  simp [dotProduct,atom,ite_mul]

noncomputable def extraAtom (A : SignalSpace n m) : Focus n m → SignalSpace n m
  | none => 0
  | some (x,E) => (A ⬝ᵥ (h.K0 *ᵥ E)) • atom x

noncomputable def brief (i : ℕ) (Q : UMP.Selection m) (y : Node n m) (R : Focus n m)
    (A : SignalSpace n m) : SignalSpace n m :=
  ((A ⬝ᵥ (h.K0 *ᵥ h.beta i Q)) + (h.extraAtom A R ⬝ᵥ h.beta i Q)) • atom y + h.extraAtom A R

theorem extra_dot (A E : SignalSpace n m) (R : Focus n m) :
    h.extraAtom A R ⬝ᵥ E = A ⬝ᵥ (h.K0 *ᵥ lastPart E R) := by
  rcases R with _|⟨x,V⟩
  · simp [extraAtom,lastPart]
  rw [extraAtom,lastPart,smul_dotProduct,test_atom,Matrix.mulVec_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,mul_comm]

theorem brief_dot (i : ℕ) (Q : UMP.Selection m) (y : Node n m) (R : Focus n m)
    (A E : SignalSpace n m) :
    h.brief i Q y R A ⬝ᵥ E = A ⬝ᵥ (h.K0 *ᵥ h.substitute i Q y R E) := by
  rw [brief,add_dotProduct,smul_dotProduct,smul_eq_mul,test_atom,substitute,
    Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,
    ← h.extra_dot,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

theorem brief_equation (run : Change.Lineage G.matrix s t h.code)
    (lit : h.Illuminated Q) (hi : h.family.keep k i)
    (path : h.Ending i Q z j) (high : h.target i Q < h.level z)
    (read : h.Readable i Q y) {R : Focus n m} (factor : h.Factor j Q (h.level z) R)
    (v : h.Legal i Q (h.level z) C) :
    h.brief i Q y R (glyph (h.code z)) ⬝ᵥ h.majorPart C = h.gauge z (h.majorPart C) := by
  rw [h.brief_dot]
  exact (h.short_gauge run lit hi path high read factor v).symm

theorem brief_support {R : Focus n m} (nz : h.brief i Q y R C x ≠ 0) :
    x = y ∨ ∃ E, R = some (x,E) := by
  by_cases eq : y = x
  · exact .inl eq.symm
  right
  rw [brief,Pi.add_apply,Pi.smul_apply,smul_eq_mul,atom,ite_eq_right eq,mul_zero,zero_add] at nz
  rcases R with _|⟨u,E⟩
  · exact (nz rfl).elim
  by_cases p : u = x
  · exact ⟨E,by rw [p]⟩
  rw [extraAtom,Pi.smul_apply,smul_eq_mul,atom,ite_eq_right p,mul_zero] at nz
  contradiction

end GMP.Panels.FrozenChart
