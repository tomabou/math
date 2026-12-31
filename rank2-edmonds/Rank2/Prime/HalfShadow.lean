import Rank2.Prime.Shadow

/-! The local wedge and line equations guarantee a silent completion of the inactive-side case. -/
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

open scoped Classical
variable {p q : Fin m → Fin m}

def eraseOff (W : Cells m K) (p : Fin m → Fin m) (i : Fin m) : K := -P W (p i) i

def bendOff (W : Cells m K) (p q : Fin m → Fin m) (i : Fin m) : K :=
  (P W i (q i) - P W (p (q i)) (q i)) / H W i (q i)

theorem Spokes.clear (h : Spokes W (Off W)) (hw : Standard W) (hs : Half W)
    (hp : ∀ i, Far W i (p i)) (hq : ∀ i, Edge W i (q i)) :
    Clear (turn W (eraseOff W p) 0 (bendOff W p q)) := by
  intro i j hj hn
  rw [hw.turn_positive] at hj
  rw [turn_P,eraseOff,←sub_eq_add_neg]
  by_cases e : Edge W i j
  · have hx : Off W (q i) := mt (hs.same (hw.back (hq i)) (hw.back e)).mp hj
    have he := SideLabels.offset h hj (hw.back e) (hw.back (hq i)) (hp j) (hp (q i))
    rw [centered_off hj,centered_off hx,hw.swap i j,hw.swap i (q i),
      div_neg,div_neg,neg_inj] at he
    rw [bendOff,←he,mul_div_cancel₀ _ e,sub_self]
  have hv := SideLabels.rigid h hj (hw.sym (show Far W i j from ⟨hn,not_not.mp e⟩)) (hp j)
  rw [centered_off hj,centered_off hj] at hv
  rw [hv,sub_self,not_not.mp e,zero_mul,sub_zero]

theorem Half.shadow (hs : Half W) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hc : Straight W) (ha : Angles W) (hf : First W) : Shadow W := by
  choose p hp _ using hs.sites hg
  choose q hq using hg.has
  let f := eraseOff W p
  let r := bendOff W p q
  apply Shadow.back (f := f) (g := 0) (r := r) _ hw
  exact shadow_clear (hw.changed ..) (hs.changed hw ..)
    (Spokes.clear (off_spokes hs hw hg hc ha hf) hw hs hp hq) (hf.changed ..)

end Rank2.Prime
