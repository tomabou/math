import Rank2.Prime.Side
import Rank2.Prime.Mute

/-! On one inactive side, or in odd characteristic on both sides, the centered labels are rigid. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix

def centered (W : Cells m K) (i j : Fin m) := P W j i + gap W i j / 2

def Off (W : Cells m K) (i : Fin m) := ¬Positive W i

theorem inactive_zero (h : Off W i) (j : Fin m) : gap W i j = 0 :=
  Classical.byContradiction (fun e => h ⟨j,e⟩)

theorem centered_off (h : Off W i) (j : Fin m) : centered W i j = P W j i := by
  simp [centered,inactive_zero h j]

def Spokes (W : Cells m K) (B : Fin m → Prop) :=
  SideLabels W B (centered W) (fun i k => P W k i) (H W)

theorem spoke_step (hw : Standard W) (ha : Angles W) (hf : First W)
    (e : Edge W i k) (g : Edge W j k) (hn : Far W i j)
    (h : 2 * (gap W i j / 2) = gap W i j) :
    (P W k i - centered W i j) / H W i k =
      (P W k j - centered W j i) / H W j k := by
  have ht : H W i k * (gap W j i/2) + H W j k * (gap W i j/2) = 0 := by
    rw [←mul_div_assoc,←mul_div_assoc,← add_div,←angle,ha hn e g]
    exact zero_div _
  have hb := (bridge hw e g).mp (hf hn)
  rw [div_eq_div_iff e g] at hb ⊢
  rw [centered,centered]
  unfold gap at h ht ⊢
  linear_combination hb - H W j k * h + ht

theorem make_spokes (hp : Half W) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hc : Straight W) (ha : Angles W) (hf : First W)
    {B : Fin m → Prop} (hs : ∀ ⦃i j⦄, Edge W i j → (B i ↔ ¬B j))
    (hd : ∀ ⦃i⦄, B i → ∀ j, 2 * (gap W i j / 2) = gap W i j) :
    Spokes W B where
  graph := hg
  side := hs
  live := fun _ _ _ e => e
  flat := fun _ _ _ _ hn hm e => by rw [centered,centered,hc.col hn hm e,hc.ext hn hm e]
  sync := fun _ _ _ hi e g hn => spoke_step hw ha hf e g (hp.shared e g hn) (hd hi _)

theorem off_spokes (hp : Half W) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hc : Straight W) (ha : Angles W) (hf : First W) : Spokes W (Off W) :=
  make_spokes hp hw hg hc ha hf
    (fun _ _ e => not_congr (hp.separated e)) (fun i hi j => by simp [inactive_zero hi j])

theorem active_spokes (hp : Half W) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hc : Straight W) (ha : Angles W) (hf : First W) (h : (2 : K) ≠ 0) :
    Spokes W (Positive W) :=
  make_spokes hp hw hg hc ha hf hp.separated (fun _ _ _ => mul_div_cancel₀ _ h)

end Rank2.Prime
