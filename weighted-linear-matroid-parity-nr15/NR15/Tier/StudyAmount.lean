import NR15.Tier.StudyOrder
import NR15.Tier.StudyDelivered

/-! The order used at the end of the walk refines the final marked
cost on the original input, without any scale loss in passing through
the auxiliary rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge
open NR53.Substitute.Pool NR53.Wedge.Recover SignedTerminal Chart
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {e : b.Endpoint a}

theorem restrict_sum {p h : ℕ} (d : Fin (p+h) → ℤ) (J : Selection p) :
    (∑ i ∈ unextended h J,d i) = ∑ i ∈ J,d (i.castAdd h) := by
  rw [unextended,Extra.encode,sum_map,sum_disjSum,sum_empty,add_zero]
  rfl

def latest (t : Stage F) (x : Digit.Frame F) :=
  markedCost t.x.weight (t.x.decode x.2.1)

theorem real_fee (b : Witness t x) (i : Fin t.x.pairs) :
    due t x (i.castAdd (extra t.a)) = pairFee (after t x) (latest t x) i := by
  have d : costAt t x (i.castAdd (extra t.a)) = latest t x i := by
    let g := extra t.a
    change markedCost (Extra.pay g t.x.weight) (chosen (t.x.pairs+g) x.2.1) (i.castAdd g) =
      markedCost t.x.weight (chosen t.x.pairs x.2.1) i
    rw [← Stage.charge_diff,← Stage.charge_diff]
    simp [markedCost,workCost,NR53.mark]
  unfold due pairFee
  rw [b.decoded.2,d]
  have w : Fin.castAdd (extra t.a) i ∈ withExtra (after t x) (extra t.a) ↔ i ∈ after t x :=
    Extra.mem_first _ _ _
  split_ifs <;> first | rfl | tauto

theorem charge_eq (b : Witness t x) (J : Selection t.x.pairs) :
    Witness.charge t x (unextended (extra t.a) J) =
      2*(cost (latest t x) (after t x ∆ J) - cost (latest t x) (after t x)) := by
  exact (restrict_sum (h:=extra t.a) (due t x) J).trans
    ((sum_congr rfl (fun i _ => real_fee b i)).trans (fee_sum J))

namespace Record
variable {σ : ℝ} {s : Passes F σ} (u : Record s) (j : SignedTerminal.Job F)

theorem turn (j : SignedTerminal.Job F) : count j + 1 = j.t.length := by
  have := j.t.length_pos
  unfold count
  omega

theorem prices :
    latest (node s j) (u.rotated j) = (j.test s).w := by
  change _ = currentCost (j.t.frame j.t.length) (j.t.current s j.t.length)
  rw [← turn j,u.advance]
  rfl

theorem gross {p : ℕ} (J : Selection p) {K L : Selection p} {u v : Fin p → ℤ}
    (d : u = v) (h : K = L) :
    2*(cost u (K ∆ J)-cost u K) = 2*(cost v (L ∆ J)-cost v L) := by rw [d,h]

theorem projected (b : Witness (node s j) (u.rotated j)) (J : Selection j.t.x.pairs) :
    Witness.charge (node s j) (u.rotated j) (unextended (extra (node s j).a) J) =
      2*(cost (j.test s).w ((j.test s).J ∆ J)-cost (j.test s).w (j.test s).J) := by
  have h : after (node s j) (u.rotated j) = (j.test s).J :=
    (u.stationary j (count j)).trans (j.stable s).symm
  refine (charge_eq b J).trans ?_
  have d := u.prices j
  exact gross (p:=j.t.x.pairs) J (u:=latest (node s j) (u.rotated j)) (v:=(j.test s).w)
    (K:=after (node s j) (u.rotated j)) (L:=(j.test s).J) d h

end Record
end NR15.Tier.Study
