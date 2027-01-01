import FastLDMI.ReductionAudit.Preparation
import FastLDMI.ReductionShape

/-! # Uniform check for both physical reduction programs -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}
variable [Field K] [DecidableEq K] {m : Scale K ℚ}
variable {a b c i j k : ℕ} {x : A} {f : A → B} {g : B → C}
open LDMI.Prog
open Reduction.Padding Reduction.Padding.Edit
variable {V : Type} [DecidableEq V] [Fintype V] {t l W : ℕ}
variable {P : Problem V K ℚ} {w : Shape m V t l}
set_option maxRecDepth 4800

open Reduction Reduction.Physical

variable {n x y : ℕ}

set_option maxHeartbeats 1700000 in
theorem quiet_shape (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    let w := shape K n x y
    quiet (w.labelMap (ℚ × Parity n x y K)).form = true ∧
    quiet w.matrix.form = true ∧ quiet w.finish.form = true := by
  exact ⟨rfl,rfl,rfl⟩

theorem middle {P : Parity n x y K} (h : Valid P W)
    (a : W+W ≤ L) (b : 1 + labels n x y * (W+W) ≤ L) (c : dim n x y ≤ L) :
    let w := shape K n x y
    OK L w.prepare (1,P) ∧ ∀ u, OK L w.finish u := by
  obtain ⟨d,e,g⟩ := quiet_shape K n x y
  rw [← vertex_card] at b
  rw [dim_eq] at c
  refine ⟨prepare d e (W := W) ?_ a b c,fun _ => OK.silent g⟩
  intro i
  obtain ⟨k,hk,e⟩ := h.integral i
  rw [e]
  exact Fits.of_nat hk

end FastLDMI.ReductionAudit
