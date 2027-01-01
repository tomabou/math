import FastLDMI.ReductionAudit.Values

/-! # Check every scalar in the compulsory-set penalty construction -/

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

theorem prices (map : quiet (w.labelMap (ℚ × Problem V K ℚ)).form = true)
    (d : ∀ j, Fits W (P.c j)) (h : W+W ≤ L)
    (b : 1 + Fintype.card V * (W+W) ≤ L) :
    OK L w.priceProg (1,P) := by
  unfold Shape.priceProg
  apply OK.fit
  apply OK.seq
  · apply OK.pair (OK.silent rfl)
    apply OK.pair (OK.silent rfl)
    apply OK.pair _ (OK.silent map)
    exact OK.seq (OK.silent rfl) (pairs d h)
  · apply OK.put
    · apply OK.plus_of (U := 1) (V := Fintype.card V * (W+W))
      · exact OK.silent rfl
      · apply OK.sumOn (W := W+W)
        · intro i; exact OK.silent rfl
        · exact OK.silent rfl
        · intro i; exact (d i).add (d _)
        · omega
      · exact Fits.one le_rfl
      · exact totalFits (rank w.vertex) d
      · exact b
    · apply OK.tab
      intro j
      apply OK.ite
      · exact OK.silent rfl
      · apply OK.opp (OK.silent rfl)
        exact ((d _).add (d _)).grow h
      · exact OK.silent rfl

end FastLDMI.ReductionAudit
