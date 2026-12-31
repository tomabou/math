import Rank2.Prime.WeightBase

/-! For the one-sided case, a checked representative of each common neighborhood fixes both ratios. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
namespace Weight
open scoped Classical
variable {v a b : Fin m} {r : Rule} {p : Fin m → Fin m}

def slope (W : Cells m K) (v i k : Fin m) := H W i k / H W i v

def offset (W : Cells m K) (v i k : Fin m) := (P W k i - P W v i) / H W i v

structure Panel (W : Cells m K) (v : Fin m) (p : Fin m → Fin m) : Prop where
  standard : Standard W
  lines : Straight W
  separate : Half W
  chosen : Represents W v p
  checked : Direct .half W v p

theorem compare_forward (e : Edge W i v) (f : Edge W j v) (h : gap W i j ≠ 0)
    (h₁ : angle W i j v = 0) (h₂ : angle W i j k = 0) :
    slope W v i k = slope W v j k := by
  rw [slope,slope,div_eq_div_iff e f]
  apply mul_right_cancel₀ h
  unfold angle at *
  linear_combination H W i k * h₁ - H W i v * h₂

theorem compare_back (hw : Standard W) (e : Edge W i v) (f : Edge W j v)
    (h : gap W v k ≠ 0) (h₁ : angle W k v i = 0) (h₂ : angle W k v j = 0) :
    slope W v i k = slope W v j k := by
  rw [slope,slope,div_eq_div_iff e f]
  apply mul_right_cancel₀ h
  rw [angle,hw.swap i k,hw.swap i v] at h₁
  rw [angle,hw.swap j k,hw.swap j v] at h₂
  linear_combination H W i v * h₂ - H W j v * h₁

theorem offset_iff (hw : Standard W) (e : Edge W i v) (f : Edge W j v)
    (g : Edge W i k) (u : Edge W j k) (h : slope W v i k = slope W v j k)
    (hf : first W i j v = 0) :
    first W i j k = 0 ↔ offset W v i k = offset W v j k := by
  have he := (bridge hw e f).mp hf
  have hs := (show slope W v i k ≠ 0 from div_ne_zero g e)
  have hi : slope W v i k * ((P W k i - R W i j) / H W i k) =
      offset W v i k + (P W v i - R W i j) / H W i v := by
    unfold slope offset
    unfold Edge at *
    field_simp
    ring
  have hj : slope W v j k * ((P W k j - P W i j) / H W j k) =
      offset W v j k + (P W v j - P W i j) / H W j v := by
    unfold slope offset
    unfold Edge at *
    field_simp
    ring
  rw [bridge hw g u,←mul_right_inj' hs,hi,h,hj,he,add_left_inj]

namespace Panel
variable (h : Panel W v p)
include h

theorem pivot (e : Edge W i v) (f : Edge W j v) (hn : i ≠ j) :
    Valid .half W i j v :=
  (valid ⟨h.separate.shared e f hn,e,f⟩).mp (h.checked.1 i j).2

theorem same (e : Edge W i v) (f : Edge W j v) (g : Edge W i k) (u : Edge W j k)
    (ha : angle W i j k = 0) : slope W v i k = slope W v j k := by
  by_cases he : i = j
  · rw [he]
  by_cases hp : Positive W i
  · exact compare_forward e f (h.separate.on (h.separate.shared e f he) hp)
      (h.pivot e f he).1 ha
  by_cases hv : k = v
  · rw [hv,slope,slope,div_self e,div_self f]
  have hh := h.separate.shared (h.standard.back g) (h.standard.back e) hv
  have hi := (valid (show Eligible W k v i from
    ⟨hh,h.standard.back g,h.standard.back e⟩)).mp (h.checked.1 k i).1
  have hj := (valid (show Eligible W k v j from
    ⟨hh,h.standard.back u,h.standard.back f⟩)).mp (h.checked.1 k j).1
  exact compare_back h.standard e f
    (h.separate.on (h.standard.sym hh) (h.separate.alt e hp)) hi.1 hj.1

theorem labels (e : Edge W i v) (g : Edge W i k) :
    slope W v i k = slope W v (p k) k ∧ offset W v i k = offset W v (p k) k := by
  by_cases hi : i = p k
  · rw [hi]; exact ⟨rfl,rfl⟩
  obtain ⟨f,u⟩ := h.chosen e g
  have hc := (valid (show Eligible W i (p k) k from
    ⟨h.separate.shared e f hi,g,u⟩)).mp (h.checked.2 i k)
  have hs := h.same e f g u hc.1
  exact ⟨hs,(offset_iff h.standard e f g u hs (h.pivot e f hi).2).mp hc.2⟩

theorem inner (e : Edge W i v) (f : Edge W j v) (he : Eligible W i j k) :
    Valid .half W i j k := by
  obtain ⟨hn,g,u⟩ := he
  obtain ⟨hi,hi'⟩ := h.labels e g
  obtain ⟨hj,hj'⟩ := h.labels f u
  have hs := hi.trans hj.symm
  have hp := h.pivot e f hn.1
  refine ⟨?_,(offset_iff h.standard e f g u hs hp.2).mpr (hi'.trans hj'.symm)⟩
  have ha : angle W i j v = 0 := hp.1
  rw [slope,slope,div_eq_div_iff e f] at hs
  apply mul_left_cancel₀ e
  unfold angle at *
  linear_combination H W i k * ha - gap W i j * hs

end Panel

end Weight

end Rank2.Prime
