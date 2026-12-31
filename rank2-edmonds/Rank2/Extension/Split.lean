import Rank2.Extension.Cells

/-! The executable test, with elimination and all scalar operations charged. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {w : ℕ} {k : Kernels I}
  {A B C : Wire}
open Matrix Code

namespace Kernels

def ae (k : Kernels I) : Code (Two I) (Block I) := call k.times .snd .fst

def ep (k : Kernels I) : Code (Two I) (Block I) :=
  call k.times .fst ((ae k).seq (k.pivot.seq .snd))

def delta (k : Kernels I) : Code (Two I) (Block I) :=
  call .minusM .fst (call k.times (ep k) (ae k))

abbrev Outcome (I : Type) := Both (Block I) (Both Flag (Block I))

def splitCode (k : Kernels I) : Code (Two I) (Outcome I) :=
  .cond ((delta k).seq (Ready.test k))
    (.pair .fst (.pair (.flag false) (ep k)))
    (.pair (delta k) (.pair (.flag true) (numeral I false)))

variable (h : Ready k w) (E A : Sq I K)
include h

omit [DecidableEq I] in
theorem ae_eval : Eval (ae k) (E,A) (A*E) w := by
  have hh : Eval (Code.fst : Code (Two I) _) (E,A) E 0 := ⟨rfl,le_rfl⟩
  have hg : Eval (Code.snd : Code (Two I) _) (E,A) A 0 := ⟨rfl,le_rfl⟩
  exact (hg.call hh (h.times K A E)).weak (by omega)

omit [DecidableEq I] in
theorem ep_eval {P : Sq I K}
    (hp : Eval k.pivot (A*E) ((A*E).rank,P) w) : Eval (ep k) (E,A) (E*P) (3*w) := by
  have hh : Eval (Code.fst : Code (Two I) _) (E,A) E 0 := ⟨rfl,le_rfl⟩
  have hg : Eval (Code.snd : Code (Both Index (Block I)) _) ((A*E).rank,P) P 0 := ⟨rfl,le_rfl⟩
  exact (hh.call ((ae_eval h E A).seq (hp.seq hg)) (h.times K E P)).weak (by omega)

omit [DecidableEq I] in
theorem delta_eval {P : Sq I K}
    (hp : Eval k.pivot (A*E) ((A*E).rank,P) w) :
    Eval (delta k) (E,A) (Spectrum.restrict E A P) (6*w) := by
  have hh : Eval (Code.fst : Code (Two I) _) (E,A) E 0 := ⟨rfl,le_rfl⟩
  have hz := (ep_eval h E A hp).call (ae_eval h E A) (h.times K _ _)
  exact (hh.call hz (h.minus_eval E _)).weak (by omega)

theorem split_eval :
    ∃ P : Sq I K, Eval (splitCode k) (E,A) (Spectrum.split E A P) (17*w+6) ∧
      A*E*P*(A*E) = A*E := by
  obtain ⟨P,hp,ha⟩ := h.pivot K (A*E)
  refine ⟨P,?_,ha.exact⟩
  have hd := delta_eval h E A hp
  have ht := hd.seq (h.test_eval _)
  apply Eval.weak (w := 6*w+(w+2) + (1+(10*w+1))) _ (by omega)
  apply Eval.cond ht
  unfold Spectrum.split
  by_cases he : Spectrum.restrict E A P = 0
  · rw [ite_eq_left he,decide_eq_true he,ite_eq_left rfl]
    have h₁ : Eval (Code.fst : Code (Two I) _) (E,A) E 0 := ⟨rfl,le_rfl⟩
    have h₂ : Eval (Code.flag false : Code (Two I) _) (E,A) false 1 := ⟨rfl,le_rfl⟩
    exact (h₁.pair (h₂.pair (ep_eval h E A hp))).weak (by omega)
  · rw [ite_eq_right he,decide_eq_false he,ite_eq_right (by decide)]
    have h₁ : Eval (Code.flag true : Code (Two I) _) (E,A) true 1 := ⟨rfl,le_rfl⟩
    have h₂ : Eval (numeral I false : Code (Two I) _) (E,A) 0 w := h.numeral_eval (A := Two I) (E,A) false
    exact (hd.pair (h₁.pair h₂)).weak (by omega)

end Kernels
end Rank2.Extension
