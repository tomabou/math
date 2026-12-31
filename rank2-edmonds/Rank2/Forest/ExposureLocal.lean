import Rank2.Forest.ExposureCollapse

/-! Consequences already valid on an arbitrary vanishing restriction,
before any generic choice of its point. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)


structure Fork (W : Cells m K) (x u r : Fin m) : Prop where
  left : Edge W x r
  right : Edge W u r
  large : defect W x u ≠ 0
  small : defect W u x ≠ 0

theorem Fork.swap (h : Fork W x u r) : Fork W u x r :=
  ⟨h.right,h.left,h.small,h.large⟩

abbrev Good (W : Cells m K) := Silent (clean W) (Support.all m)

namespace Good
variable (h : Good W)
include h

theorem alternates : Alternates W := by
  constructor
  · intro i; simpa using h.standard.loop i
  · intro i j; simpa using h.standard.skew i j

theorem absent (hd : defect W x u ≠ 0) : ¬Edge W x u := by
  have e : Locked (clean W) x u := Or.inl (by rwa [Rank2.Prime.clean_defect])
  exact not_not.mpr (show H W x u = 0 by simpa [H] using h.standard.absent e)

theorem same (hn : ¬Edge W y x) (hm : ¬Edge W y u) (he : Edge W x u) :
    defect W y x = defect W y u := by
  rw [← gap_clean,← gap_clean]
  exact h.line_eq rfl rfl rfl (not_not.mp (mt (edge_clean ..).mp hn))
    (not_not.mp (mt (edge_clean ..).mp hm)) ((edge_clean ..).mpr he)

theorem reverse (he : Edge W i j) : Edge W j i :=
  (edge_clean ..).mp (h.standard.back ((edge_clean ..).mpr he))

theorem fork (ex : Edge W x r) (eu : Edge W u r) (hd : defect W x u ≠ 0) :
    Fork W x u r := by
  have e : Locked (clean W) x u := Or.inl (by rwa [Rank2.Prime.clean_defect])
  have gx : Edge (clean W) x r := (edge_clean ..).mpr ex
  have gu : Edge (clean W) u r := (edge_clean ..).mpr eu
  have hh := h.angle_zero rfl rfl rfl (h.standard.absent e) gx gu
  refine ⟨ex,eu,hd,fun he => ?_⟩
  rw [angle,gap_clean,gap_clean,he,mul_zero,zero_add] at hh
  exact mul_ne_zero gu hd hh

theorem fits (e : Fork W x u r) (hx : Edge W x t) (hu : Edge W u t) :
    FitsCells W x r u t :=
  fitted_clean.mp (four h rfl rfl rfl rfl (by rw [gap_clean]; exact e.large)
    ((edge_clean ..).mpr e.right) ((edge_clean ..).mpr e.left)
    ((edge_clean ..).mpr hu) ((edge_clean ..).mpr hx))

theorem distinct (hd : defect W x u ≠ 0) : x ≠ u := by
  rintro rfl
  apply hd
  rw [← gap_clean,gap,h.standard.same,sub_self]

end Good
end Rank2.Expose

