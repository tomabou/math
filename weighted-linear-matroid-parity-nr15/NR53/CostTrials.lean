import NR53.SetClock
import NR53.ProbeGap
import NR53.TieCheck

/-! Simultaneous trial rows for a signed chart of ordinary pairs.
The full contact rows are copied before any trimming takes place. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
open Wedge Skew.Hubs
variable {e₀ : ℕ} {L : Prices r e₀} {w : Fin p → ℤ} {Q : Finset (Name p S)}

open Front
variable {n : ℕ} {D : Family F (Fin n) (Name p S)} {H : Type}
  {R : Hubs D H} {x : PricedData F} {g : Fin n → Prop}
  {place : End p S → Fin n}
variable {M : ℕ} {d : Mem ℕ}

namespace Physical
variable (h : Physical A e R place g)
include h

theorem old_tags : Function.Injective R.tag := by
  intro i j q
  have y : place (i,true) = place (j,true) := by rw [← h.hub_slot,← h.hub_slot,q]
  exact congrArg Prod.fst (h.inj y)

theorem no_contact (i : Name p S) : D.B (R.tip i) (R.hub (R.tag i)) = 0 := by
  rcases i with i|i
  · rw [h.tip_slot,h.hub_slot]
    by_cases u : i ∈ J
    · exact h.rows (.inl (⟨i,u⟩,false)) (.inl (⟨i,u⟩,true))
    · exact h.cols i i u u false true
  · rw [D.form.entry,h.isolated.silent _ (h.dummy_gate i),neg_zero]

theorem clean : NoInside R D.B := by
  intro i j q
  rcases R.cover i with u|⟨k,rfl⟩ <;> rcases R.cover j with v|⟨l,rfl⟩
  · exact (u.trans ((congrArg R.hub q).trans v.symm)) ▸ D.form.diagonal _
  · rw [u,q,D.form.entry,neg_eq_zero]; exact h.no_contact _
  · rw [v,← q]; exact h.no_contact _
  · have := h.old_tags (show R.tag k = R.tag l from q)
    subst l; exact D.form.diagonal _

end Physical

def copies (x : PricedData F) (d : Mem ℕ) (r : ℕ) : Packet F :=
  ((x,0,0,fun _ => 0),r,rectangle r x.1.1.1 (fun i => edge x.1 (d i)))

namespace SignedChart
variable (u : SignedChart A e w L R place g x)
include u

theorem on_root (d : Mem ℕ) : OnRoot R (copies x d r).1 := by
  refine ⟨u.layout,u.nonneg,fun i m => ?_,?_⟩
  · change (0:ℤ) ≤ 0 + x.2 i.val
    rw [u.zero i m,zero_add]
  intro i
  change tint (x.2 (R.hub (R.ofAxis i))) = tint (x.2 i)
  rcases R.cover i with e|⟨a,rfl⟩
  · rw [← e]
  · have h := congrFun u.price a
    change x.2 (R.tip a) + x.2 (R.hub (R.ofAxis (R.tip a))) = charge J S w L a at h
    apply Fin.ext
    simp only [tint]
    rcases a with i|i <;> simp only [charge,Sum.elim_inl,Sum.elim_inr] at h <;>
      (try split_ifs at h) <;> omega

end SignedChart

variable [DecidableEq F] [Fintype H]

theorem trial_gaps (u : SignedChart A e w (shift L M) R place g x)
    (f : ∀ i : ↥S, d i.val.val = (R.tip (.inr i)).val)
    (q : Completed A J S) (a : Completed A K ∅) :
    Locations.Gaps A w L J S
      (fun i => (minimumFees (copies x d r) i.val.val).2 - 2*(M:ℤ) - 2*L.price i.val) := by
  apply u.toPhysical.from_readout q a
  intro i
  have h := minimum_correct (x := copies x d r) (u.on_root d) u.toPhysical.clean
    (show i.val.val < (copies x d r).2.1 from i.val.isLt)
  have v : trialRow n (copies x d r) i.val.val = D.B (R.tip (.inr i)) := by
    ext j
    simp only [trialRow,copies,plainRow,u.layout.length,rectangle_in _ i.val.isLt j.isLt,f,u.layout.mat]
  unfold accepts at h
  rw [v] at h
  simp only [copies,u.price] at h
  exact h

end NR53.Ordinary
