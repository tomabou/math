import Rank2.Resize.Cost
import Rank2.Program

/-! A single core program is needed at each reduced width, for each
choice of output. Neither original dimension nor the original number
of variables is used to select this program. -/
set_option autoImplicit false
namespace Rank2.Resize
open UniformMM Polynomial RightBasis
open Synth (Family Contract slack slack_pos)
variable {C i : ℕ} {B : Config} {D E s t ε : ℝ} {F : Family}

def core (F : Family) (full : Bool) : Core :=
  fun _ _ _ h d => (F (4*d) (4*d) d full).run h

def config (i : ℕ) := squareConfig 1 (i+1) (by decide) (by omega)

def fast (i : ℕ) (full : Bool) : Algorithm :=
  applyCore (config i) (core (program i) full)

theorem config_ok (i : ℕ) :
    ∃ C D E, Valid (config i) C D E (9/4+slack i) := by
  obtain ⟨C,_,hc⟩ := squareConfig_ok (show 0 < 1 by decide) (show 0 < i+1 by omega)
  push_cast at hc
  obtain ⟨D,E,h⟩ := valid (by have := slack_pos i;unfold slack at *;linarith) hc
  exact ⟨C,D,E,h⟩

noncomputable def power (ε : ℝ) (full : Bool) (d : ℕ) :=
  (width d:ℝ) ^ ((if full then 7/2 else 599/200) + ε)

noncomputable def fastTime (ε : ℝ) (full : Bool) (n p m : ℕ) :=
  front (9/4+ε) n p m + power ε full (size n p m)

theorem rated (he : 0 < ε) (hf : Contract ε F) :
    ∃ A : ℝ, 0 < A ∧ ∀ full, Rated (core F full) full (fun d => A*power ε full d) := by
  obtain ⟨D,Q,hD,hq⟩ := hf
  let t := 9/4+ε
  refine ⟨D*(9^t+1),by positivity,fun full => ⟨Q,fun d => ?_⟩⟩
  obtain ⟨_,h,hb⟩ := hq (4*d) (4*d) d full
  refine ⟨(F (4*d) (4*d) d full).longest,?_,?_,hb⟩
  · apply (h ℚ 0 bits).2.2.1.trans
    have ht : (width d:ℝ)^t ≤ power ε full d := by
      unfold power
      apply width_power
      unfold t
      split <;> linarith
    have hl := (core_extent (show 0 ≤ t by unfold t;linarith) d).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
    change D*((extent (4*d) (4*d) d:ℝ)^t + power ε full d) ≤ _
    apply (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) hD.le).trans
    exact le_of_eq (by ring)
  · intro K _ _ g a
    obtain ⟨hr,hw,_,ho⟩ := h K a (height g)
    exact ⟨hr,hw,ho⟩


theorem fast_verified (hi : slack i ≤ ε) (hp : Contract ε (program i)) :
    ∃ A : ℝ, 0 < A ∧ ∀ full, Verified (fast i full) full
      (fun n p m => A * fastTime ε full n p m) := by
  obtain ⟨C,D,E,hv⟩ := config_ok i
  obtain ⟨A,hA,hq⟩ := rated ((slack_pos i).trans_le hi) hp
  refine ⟨_,add_pos hA hv.factor_pos,fun full => ?_⟩
  exact hv.pay (hq full) hA (G:=power ε full) (fun _ => le_rfl)
    (fun _ => by unfold power;positivity) (by linarith : 9/4+slack i ≤ 9/4+ε)

end Rank2.Resize

