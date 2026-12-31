import Rank2.OnlineLocal.RunnerPlan
import Rank2.OnlineLocal.ToolsPlan
import Rank2.OnlineLocal.FixedFee

/-! A profile fixes all calls to the three external routines. The
test for running a local step depends only on integer dimensions.
For shapes outside its guaranteed range the uniform plan returns
the zero displacement. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Local.Improve Local.History Polynomial

structure Profile where
  read : RunnerPlan.Family
  update : RunnerPlan.Family
  solve : Border.ToolsPlan

namespace Profile
variable {d n m p k i l C : ℕ} {δ : ℝ} {v : Profile}

noncomputable def gear (v : Profile) (i k : ℕ) (h : 2*m ≤ d) : Gear d m k :=
  ⟨⟨⟨v.read d (k^2) 1,v.solve d (k^2),OnlineFast.groups i d (2*m)⟩,
    v.update d (slots k) 2⟩,h,v.read d (slots k) 1,v.solve d (slots k)⟩

def admitted (l d p m k : ℕ) :=
  0 < k ∧ p ≤ 4*Rank2.width m ∧ 2*m ≤ d ∧ (l+1)*Rank2.width (slots k)^2 ≤ d

instance (l d p m k : ℕ) : Decidable (admitted l d p m k) := by
  unfold admitted; infer_instance

noncomputable def plan (v : Profile) (i l : ℕ) : OnlineLocal.Plan :=
  fun d n p m k => if h : admitted l d p m k then
    program (v.gear i k h.2.2.1) n p else Verify.noMove d n p m

theorem coverage {E : ℕ} (hk : 0 < k) (he : k^7 ≤ E*Rank2.width m)
    (hd : Stage.Size d n p m (demand (l+1) E)) : admitted l d p m k := by
  refine ⟨hk,hd.2.1,?_,?_⟩
  · have hu : m ≤ Rank2.width m ^ 2 :=
      (show m ≤ Rank2.width m by unfold Rank2.width;omega).trans
        (Nat.le_self_pow (by decide) _)
    exact (Nat.mul_le_mul (by unfold demand;omega : 2 ≤ demand (l+1) E) hu).trans hd.2.2
  have hg := Nat.mul_le_mul_left (l+1) (Nat.pow_le_pow_left (slots_le hk he) 2)
  rw [mul_pow,←mul_assoc] at hg
  exact (hg.trans (Nat.mul_le_mul_right _ (by unfold demand;omega :
      (l+1)*stretch E^2 ≤ demand (l+1) E))).trans hd.2.2

theorem admitted.slot (h : admitted l d p m k) : l*Rank2.width (slots k)^2 ≤ d :=
  (Nat.mul_le_mul_right _ (Nat.le_succ l)).trans h.2.2.2

theorem admitted.short (h : admitted l d p m k) : l*Rank2.width (k^2)^2 ≤ d :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (slots_ge h.1) 1) 2)).trans
    h.slot

theorem admitted.big (h : admitted l d p m k) : slots k ≤ d := by
  have hg : Rank2.width (slots k) ^ 2 ≤ d :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos l)).trans h.2.2.2
  exact (Nat.le_add_left ..).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hg)

theorem admitted.enough (h : admitted l d p m k) : l ≤ d :=
  (Nat.le_mul_of_pos_right _ (by unfold Rank2.width;positivity)).trans h.slot

theorem admitted.pos (h : admitted l d p m k) : 0 < slots k :=
  (pow_pos h.1 2).trans_le (slots_ge h.1)

structure Valid (v : Profile) (a : Pack) (δ : ℝ) (i l : ℕ) : Prop where
  positive : 0 < a.label ∧ 0 < a.read ∧ 0 < a.update
  grid : 2*i ≤ l
  label : OnlineFast.Classes i δ a.label a.labels
  read : RunnerPlan.Valid v.read (1/2) l a.read a.query
  update : RunnerPlan.Valid v.update δ l a.update a.ledger
  solve : ∀ d m, l*Rank2.width m^2 ≤ d →
    Reach.Fits (v.solve d m) (a.amount m) a.G a.point a.align

theorem Valid.available {a : Pack} (e : Valid v a δ i l)
    (h : admitted l d p m k) : ∃ w, Available a (v.gear i k h.2.2.1) δ w := by
  obtain ⟨w,hz,hp⟩ := e.label d (2*m) (e.grid.trans h.enough)
  exact ⟨w,h.1,hz,hp,
    e.read _ _ _ h.short (pow_pos h.1 _) (Or.inl rfl),
    e.solve _ _ h.short,e.update _ _ _ h.slot h.pos (Or.inr rfl),
    e.read _ _ _ h.slot h.pos (Or.inl rfl), e.solve _ _ h.slot⟩

structure Parts (v : Profile) (l C : ℕ) where
  read : RunnerPlan.Works v.read l C
  update : RunnerPlan.Works v.update l C
  solve : ∀ d m, LensRun.Ready (v.solve d m) C C

end Profile
end Rank2.OnlineLocal
