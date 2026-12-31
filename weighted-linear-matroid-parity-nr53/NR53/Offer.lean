import NR53.SignedCost
import NR53.ForcedCost
import NR53.Jump

/-! Dictionary costs of the required terminal trials. Shifting all
unit prices by M sets the travel horizon to 2M, and adds exactly
4M to the doubled slack of each two-unit exchange. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
open Wedge Skew.Hubs
variable {I H : Type} [Fintype I] [DecidableEq I]
  {D : Family F I (Name p S)} {R : Hubs D H} {place : End p S → I} {g : I → Prop}
  {m : ℕ} {L : Prices r m} {w : Fin p → ℤ} {M : ℕ} {i : ↥S}

def shift (L : Prices r m) (M : ℕ) : Prices r m :=
  { L with price := fun i => L.price i - M }

theorem shift_slack (h : Augment A J S K T) (L : Prices r m) (M : ℕ) (w : Fin p → ℤ) :
    slack w (shift L M) J S K T = slack w L J S K T + 2*(M:ℤ) := by
  obtain ⟨x,y,n,e⟩ := card_eq_two.mp h.2.2
  rw [slack_formula h.2.1,slack_formula h.2.1,e]
  simp [cost,n,shift]
  ring

def offer (R : Hubs D H) (J : Selection p) (w : Fin p → ℤ) (L : Prices r m)
    (M : ℕ) (i : ↥S) (v : ℤ) :=
  ∃ Q, R.success (D.B (R.tip (.inr i))) Q ∧ ∑ a ∈ Q, charge J S w (shift L M) a = v

namespace Physical
variable (q : Physical A e R place g)
include q

theorem tip_slot (u : Name p S) : R.tip u = place (u,false) :=
  q.lab {u} (⟨u,mem_singleton_self _⟩,false)

theorem hub_slot (u : Name p S) : R.hub (R.tag u) = place (u,true) :=
  q.lab {u} (⟨u,mem_singleton_self _⟩,true)

theorem dummy_gate (i : ↥S) : g (R.hub (R.tag (.inr i))) := by
  rw [q.hub_slot,q.mask]
  exact ⟨rfl,i,rfl⟩

theorem temporary (i : ↥S) : R.Temporary (.inr i) := by
  refine ⟨?_,q.isolated.silent _ (q.dummy_gate i),q.isolated.offGate _ ?_⟩
  · intro j d
    have y : place (j,true) = place ((.inr i),true) := by
      rw [← q.hub_slot,← q.hub_slot,d]
    exact congrArg Prod.fst (q.inj y)
  · rw [q.tip_slot,q.mask]
    simp [dummy]

theorem offer_iff (u : Completed A J S) (v : ℤ) :
    offer R J w L M i v ↔
      ∃ K T, Augment A J S K T ∧ i.val ∈ S \ T ∧
        v - 2*(M:ℤ) - 2*L.price i.val = 2*slack w L J S K T := by
  unfold offer
  rw [(q.temporary i).read_cost q.isolated (q.dummy_gate i)]
  constructor
  · rintro ⟨Q,y,b,d⟩
    obtain ⟨K,T,z⟩ := describe J Q
    have h := (q.detects u z).mp b
    refine ⟨K,T,h,(z.unit i).mp y,?_⟩
    rw [z.total_charge,shift_slack h] at d
    simp only [charge,Sum.elim_inr,shift] at d
    omega
  · rintro ⟨K,T,h,c,d⟩
    obtain ⟨Q,z⟩ := encode J K h.2.1
    refine ⟨Q,(z.unit i).mpr c,(q.detects u z).mpr h,?_⟩
    rw [z.total_charge,shift_slack h]
    simp only [charge,Sum.elim_inr,shift]
    omega

end Physical
end NR53.Ordinary
