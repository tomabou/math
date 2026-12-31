import Rank2.Forest.ExposureStatic

/-! The one-site tests at a stabilized chart. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)

open Rank2.Prime (At AM TM Ray Ext inc ind lhs mid rhs ray)
variable {U : Mid m (Ext K)}


open Internal.Pulse (lift lift_H lift_gap to_lift step Model)
variable {Z : Cells m (Ext K)}


structure Stable (W : Cells m K) : Prop where
  silent : Silent (clean W) (Support.all m)
  sample : ∀ k, ∃ Z, Snapshot (clean W) k Z ∧
    ∀ i j, H W i j = 0 → H Z i j = 0 ∧ (defect W i j = 0 → defect Z i j = 0)

theorem Static.stable (h : Static a C b) : Stable (Rect.normal a C b) := by
  refine ⟨h.silent,fun k => ?_⟩
  obtain ⟨U,hr⟩ := ray C (pin k)
  refine ⟨_,h.model hr,?_⟩
  exact h.frozen _ _ (Pulse.sample_ray hr) ((h.step hr).local_.framed (h.step hr).active)

theorem Still.wall (h : Still a C b)
    (hu : H (Rect.normal a C b) u t = 0) (hr : H (Rect.normal a C b) r t = 0)
    (e : Edge (Rect.normal a C b) u r) :
    P (Rect.normal a C b) u t = P (Rect.normal a C b) r t ∧
      R (Rect.normal a C b) t u = R (Rect.normal a C b) t r := by
  obtain ⟨U,hs⟩ := ray C (pin u)
  have hh := (h.model hs).wall (u := u) (r := r) (t := t) h.silent rfl rfl rfl
    (by rw [H,Rank2.Prime.clean_H];exact hu)
    (by rw [H,Rank2.Prime.clean_H];exact hr) ((edge_clean _ _ _).mpr e) (h.absent hs hr)
  simpa [P,R] using hh

theorem Stable.none (h : Stable W) (hn : H W i j = 0) : H W j i = 0 := by
  have hh : H (clean W) i j = 0 := by rw [H,Rank2.Prime.clean_H]; exact hn
  have he := h.silent.standard.noEdge hh
  simpa [H] using he

theorem Stable.wedge (h : Stable W) (hn : H W u t = 0) (eu : Edge W u r) (et : Edge W t r) :
    Wedge (clean W) u t r := by
  obtain ⟨Z,hs,hz⟩ := h.sample r
  exact hs.wedge h.silent.standard (by simpa [H] using hn)
    ((edge_clean ..).mpr eu) ((edge_clean ..).mpr et) (hz _ _ hn).1 (hz _ _ (h.none hn)).1

theorem Stable.spread (h : Stable W) (hn : H W x u = 0) (hx : H W x t = 0) (hu : H W u t = 0)
    (du : defect W u t = 0) (dx : defect W x t = 0) : Expose.spread (clean W) x u t = 0 := by
  obtain ⟨Z,hs,hz⟩ := h.sample x
  exact hs.spread h.silent.standard (by simpa [H] using hn) (by simpa [H] using hx)
    (by simpa [H] using hu) (by rwa [gap_clean]) (by rwa [gap_clean]) ((hz _ _ hu).2 du)

theorem Stable.five (h : Stable W)
    (hd : defect W x u ≠ 0) (eu : Edge W u r) (ex : Edge W x r) (et : Edge W t r)
    (hu : H W u t = 0) (hx : H W x t = 0)
    (du : defect W u t = 0) (dt : defect W t u = 0)
    (dx : defect W x t = 0) (dy : defect W t x = 0) :
    FitsCells W x r u t := by
  have he : gap (clean W) x u ≠ 0 := by rwa [gap_clean]
  have hl : Locked (clean W) u x := h.silent.standard.locked_iff.mpr (.inr he)
  have hn := h.silent.standard.absent hl
  have hn' : H W x u = 0 := h.none (by simpa [H] using hn)
  have a := Expose.wedge h.silent rfl rfl rfl hl ((edge_clean ..).mpr eu) ((edge_clean ..).mpr ex)
  apply fitted_clean.mp
  exact five_pivot h.silent.standard a he (h.silent.angle_zero rfl rfl rfl hn a.a a.b)
    (h.spread hn' hx hu du dx) (h.wedge hu eu et) (h.wedge hx ex et)
    (by simpa [H] using hu) (by simpa [H] using hx)
    (by rwa [gap_clean]) (by rwa [gap_clean]) (by rwa [gap_clean]) (by rwa [gap_clean])

end Rank2.Expose

