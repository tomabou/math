import NR53.TieLabOutputGoal
import NR53.TieLabOutputEstimate

/-! The output pair is forced by evaluation of the displayed loop. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flow
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ}

def receipt (p : Flow F (Input F) (Mem Bool)) (x : Input F) : Mem Bool × ℕ :=
  let y := p.run 0 x
  (tab false (outputCells x) y.val, y.ticks + (8+outputCells x*(y.extra+4)))

theorem receipt_run (p : Flow F (Input F) (Mem Bool)) (x : Input F)
    (h : (p.run 0 x).valid) :
    (materialize p).Returns x (receipt p x).1 (receipt p x).2 := by
  rw [Returns,materialize_run]
  exact ⟨h,rfl,rfl⟩

/-! The exact publication time satisfies the required uniform inequality. -/
section
open Branched.SweepDigits

theorem charged_receipt (p : Flow F (Input F) (Mem Bool)) (x : Input F)
    {C D d W : ℕ} {s : Mem Bool} (a : 0 < ε) (b : x.bounded W)
    (u : MeteredAt (p.run 0 x) s (C*totalTime (Phase.total ε d) x) (D*laneCap x)) :
    Within ε (5*(((C+12)*(D+1))*22000021)+1) (d+1+1)
      x.rows x.pairs W (receipt p x).2 := by
  have g := NR53.total_budget (Phase.total_budget F a d) x
  exact publication_within a b
    (charged_publication g (output_size a d x) u.2.2.1 u.2.2.2)

/-! Close the active algorithm with physical output and the degenerate guard. -/
theorem publish_close (a : 0 < ε) (d : ℕ) {f : Active F → Mem Bool}
    (h : Paced F Subtype.val f (Phase.total ε d) (fun i => laneCap i.val))
    (v : ∀ i : Active F, i.val.correct (f i)) : ExplicitGoal F ε := by
  have b := Phase.total_budget F a d
  obtain ⟨p,C,D,t⟩ := paced_positive (Q:=laneCap) b h
  refine ⟨p,5*(((C+12)*(D+1))*22000021)+1,d+1+1,by omega,fun x W w => ?_⟩
  have u := t x 0 (D*laneCap x) (Nat.zero_le _) le_rfl
  have r := receipt_run p x u.2.1
  have q : x.correct (p.run 0 x).val := by rw [u.1]; exact correct_positive v x
  exact ⟨receipt p x,⟨r,output_correct _ _ q,charged_receipt p x a w u,rfl,rfl⟩,
    fun _ g => Prod.ext (unique g.1 r).1 (unique g.1 r).2⟩

end

end NR53.Flow
