import Rank2.OnlineMeso.Ready
import Rank2.OnlineBatch.Speed
import Rank2.OnlinePivot.Speed
import Rank2.OnlineLocal.Kits

/-! Assemble the batch, local, and middle stages. The gap bounds are used
only in the correctness proof. The evaluator calls each program once on
the checkpoint returned by its predecessor. -/
set_option autoImplicit false
namespace Rank2.OnlineMeso
open Online
variable {ε : ℝ} {c a u b : ℕ} {f g : Plan}

def joinRun (s t : Guard Plan) (e : BoundedExec s.spec c a) (r : BoundedExec t.spec u b) :
    BoundedExec (thenDo s.spec t.spec) (max c u) (a+b+32) :=
  fun d n p m => sequence
    ((e d n p m).mono (Nat.mul_le_mul_right _ (le_max_left ..)) le_rfl)
    ((r d n p m).mono (Nat.mul_le_mul_right _ (le_max_right ..)) le_rfl)

theorem joined (e : BoundedExec f c a) (r : BoundedExec g u b) :
    Nonempty (BoundedExec (thenDo f g) (max c u) (a+b+32)) := by
  let x : BoundedExec (Guard.wrap f).spec c a := by rw [Guard.spec_wrap]; exact e
  let y : BoundedExec (Guard.wrap g).spec u b := by rw [Guard.spec_wrap]; exact r
  have h := joinRun _ _ x y
  rw [Guard.spec_wrap, Guard.spec_wrap] at h
  exact ⟨h⟩

abbrev AllPhases := ∀ δ : ℝ, 0 < δ →
  Small δ ∧ High δ ∧ Medium δ ∧ OnlineLocal.StationRun.Fast δ

theorem warmHalf (h : AllPhases) :
    ∃ p c a, Warm p (1/2) ∧ Nonempty (Executes p c a) :=
  warm (by norm_num) (h _ (by norm_num)).1

theorem batch (h : AllPhases) (hε : 0 < ε) :
    ∃ p c a, Batch p ε ∧ Nonempty (BoundedExec p c a) := by
  obtain ⟨f,c,a,r,⟨t⟩⟩ := OnlineLocal.Border.kits (warmHalf h)
  exact Online.Batch.speed r t hε.le

theorem combine (h : AllPhases) (hε : 0 < ε) (hs : OnlinePivot.Ready ε) :
    ∃ f c a, Rated f (fun m => 2*m) (fun _ => 0) (599/200+ε) ∧
      Nonempty (BoundedExec f c a) := by
  obtain ⟨f,c,a,⟨B,hf⟩,⟨e⟩⟩ := batch h hε
  obtain ⟨g,B',u,b,hg,⟨r⟩⟩ := hs B
  obtain ⟨h₁,h₂,h₃,_⟩ := h _ (half_pos hε)
  obtain ⟨p,v,d,hp,⟨s⟩⟩ := middle hε h₁ h₂ h₃ B'
  obtain ⟨z⟩ := joined e r
  exact ⟨_,_,_,thenRate (thenRate hf hg) hp,joined z s⟩

end Rank2.OnlineMeso
