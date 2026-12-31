import Rank2.OnlineBatch.Uniform
import Rank2.OnlineBatch.Radius
import Rank2.OnlineBatch.Fuel

/-! The logical plan and size bounds. Empty pencils preserve the
given point without invoking any of the positive-size routines. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000
namespace Rank2.Online.Batch
open Large Large.Batch Polynomial
variable {Q l d n p m : ℕ}

abbrev Ready (l d n p m : ℕ) :=
  0<m ∧ n ≤ 4*width m ∧ p ≤ 4*width m ∧ l*width m^2 ≤ d

def idle (d n p m : ℕ) : Stage d n p m := .seq .snd (.seq .snd .snd)

namespace Schedule

noncomputable def launch (s : Schedule Q l) (d n p m r : ℕ)
    (h : Ready l d n p m) (hr : r=Scale.size Q m) : Stage d n p m :=
  Fuel.code (s.device d m r h.2.2.2 hr) h.2.1 h.2.2.1

noncomputable def plan (s : Schedule Q l) : Plan := fun d n p m =>
  if h : Ready l d n p m then s.launch d n p m (Scale.size Q m) h rfl else idle d n p m

theorem timed (s : Schedule Q l) {ε : ℝ} (he : 0 ≤ ε) : Online.Batch s.plan ε := by
  obtain ⟨P,hP⟩ := Large.Batch.Height.uniform s.G s.R s.Z
  refine ⟨534*(Q+2)^3184,l,Scale.constant Q,envelope P Q,Scale.positive Q,?_⟩
  intro d n p m h
  rw [plan]
  split
  · next hh =>
    exact ⟨_,Large.Batch.fixed (s.device d m _ hh.2.2.2 rfl) hP h.1 h.2.1,
      Scale.time Q m he⟩
  next hh =>
    have hm : m=0 := Nat.eq_zero_of_not_pos fun hm => hh ⟨hm,h⟩
    refine ⟨0,?_,?_⟩
    · intro K _ _ g b h' z a S t _ _ ht hp
      refine ⟨t,⟨rfl,Nat.zero_le _,Nat.zero_le _⟩,
        fun i => (ht i).trans (Nat.le_add_right ..),?_⟩
      apply Nat.le_trans hp
      exact Nat.add_le_add_left (by rw [hm];exact Nat.zero_le _) _
    rw [Nat.cast_zero]
    exact mul_nonneg (Scale.positive Q).le (by positivity)

end Schedule
end Rank2.Online.Batch
