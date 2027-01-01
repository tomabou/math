import FastLDMI.ReductionAudit.Penalty

/-! # All arithmetic in the preparation and decoding pair -/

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

theorem prepare (map : quiet (w.labelMap (ℚ × Problem V K ℚ)).form = true)
    (mx : quiet w.matrix.form = true)
    (d : ∀ j, Fits W (P.c j)) (h : W+W ≤ L)
    (b : 1 + Fintype.card V * (W+W) ≤ L)
    (e : Fintype.card (Axes (Fin t) (Fin l)) + 1 ≤ L) :
    OK L w.prepare (1,P) := by
  unfold Shape.prepare
  apply OK.fit
  exact OK.pair (OK.silent rfl)
    (OK.pair (OK.seq (OK.silent rfl) (OK.silent mx)) (OK.pair (measure e) (prices map d h b)))

end FastLDMI.ReductionAudit
