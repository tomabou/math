import WLMI.ThreadBits.RapidFinish
import WLMI.ThreadBits.SurveyRoute
import WLMI.ThreadBits.SurveyJet

/-! # Adaptive two-sided support search spends only additive field height -/
noncomputable section
namespace WLMI.ThreadBits.Scanning
open WLMI.Twin (tree)
open WLMI.Model
variable {K X : Type} [Field K] [DecidableEq K] {n r N h k l d : ℕ}
    {J : Half.Kit K r n d N h l} {P : Conga.Inserter J k (k+1)}

set_option maxRecDepth 4096
set_option maxHeartbeats 350000

theorem change : clean (tree (Build.changeCell (K:=K) (X:=X) (n:=n)).program) := by
  unfold Build.changeCell Build.limit Build.table
  simp only [tree,clean]
  rw [Pending.cast_program]
  · rfl
  · funext x
    simp only [Function.update_apply]

theorem deciding (n r d : ℕ) : clean (tree (Half.decisionCode (K:=K) (n:=n) (r:=r) (d:=d)).program) := by
  have hr : clean (tree (Half.resumeCode (K:=K) (n:=n) (r:=r) (d:=d)).program) :=
    clean.seq (clean.pair (clean.pair (clean.seq rfl change)
      (clean.pair (clean.seq rfl change) (clean.seq rfl change))) rfl) rfl
  exact clean.option rfl rfl (clean.seq rfl
    (clean.sum rfl rfl (clean.option rfl rfl (clean.seq rfl (clean.option rfl rfl hr)))))

def shortCost (n r N h k : ℕ) := h+r*cost N h k+(n+r+1)*cost N h k

theorem Ops.half (D : Ops J k P) : Easy (tree (Half.search J P)) (shortCost n r N h k) := by
  apply Easy.repeatUntil
  · exact Easy.snd rfl (Easy.fold (Easy.after rfl D.spawn) (Easy.after rfl D.operation))
  · exact Easy.either
      (clean.seq (clean.pair rfl (clean.pair rfl (clean.seq rfl D.lookup))) (deciding _ _ _))
      (Easy.before (Easy.snd rfl (Easy.after rfl D.operation)) rfl)
      ((Easy.free rfl).mono (Nat.zero_le _))


end WLMI.ThreadBits.Scanning
end
