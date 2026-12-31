import Rank2.Forest.TariffTerms

/-! Instantiate both rectangular products independently of the
actual gap in a band. The largest allowed width is used to prepare
the templates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Tariffs
open Stripe MM

variable {m n a b d w u H r i j k A L : ℕ} {α β x e ε η C D U c z : ℝ} {s : Bool}


def Schedule (s : Bool) (α β x e η C : ℝ) (L : ℕ) :=
  ∀ m a, side (width m) α ≤ a → a ≤ side (width m) x →
    ∃ w u r, Terms s m a (side (width m) β) (side (width m) x) w u (L*width m) r ∧
      Due m a r e η C

theorem raise {M B D W h h' : ℕ} (hh : Envelope M B D W h) (hv : h ≤ h') :
    Envelope M B D W h' :=
  ⟨hh.toFull.weaken le_rfl hv,hh.toBudget⟩

theorem schedule (he : 0 < η) (h : Band s α β x e) :
    ∃ (C : ℝ) (L : ℕ), 100 ≤ C ∧ Schedule s α β x e η C L := by
  obtain ⟨B,_,hB⟩ := scaled (h.cycle η he) (by decide : 0 < 8)
  obtain ⟨D,_,hD⟩ := scaled (h.epoch η he) (by decide : 0 < 8)
  let C := 100+(B:ℝ)+2*D
  have hc : 100 ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) B,Nat.cast_nonneg (α := ℝ) D]
  refine ⟨C,B+D,hc,?_⟩
  intro m a ha hu
  obtain ⟨w,hw,h₁⟩ := hB _ (pos m)
  obtain ⟨u,hv,h₂⟩ := hD _ (pos m)
  rw [side_one] at hv
  have h₃ := raise hw (Nat.mul_le_mul_right (width m) (Nat.le_add_right B D))
  have h₄ := raise hv (Nat.mul_le_mul_right (width m) (Nat.le_add_left D B))
  obtain ⟨r,p⟩ := ceiling h he hc ha hu
  have h₅ : (B:ℝ) ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) D]
  have h₆ : 2*(D:ℝ) ≤ C := by unfold C; linarith [Nat.cast_nonneg (α := ℝ) B]
  have h₇ : w ≤ a*r := by exact_mod_cast h₁.trans (p.pay h₅ le_rfl)
  have h₈ := p.epoch h ha hu (Nat.cast_nonneg D) h₆ h₂
  exact ⟨w,u,r,complete p he h ha hu h₃ h₄ h₇ h₈,p⟩

end Rank2.Forest.Tariffs

