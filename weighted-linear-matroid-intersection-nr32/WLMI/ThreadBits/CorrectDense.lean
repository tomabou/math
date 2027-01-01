import WLMI.ThreadBits.Origin
import WLMI.ThreadBits.Equipment

/-! # Materializing a graph for the backward price correction -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

namespace Dense
variable {T : Glass K n t} {price : ℕ → ℕ}

theorem support (h : Ready C T price) (A : Family K n) (a : Colors n)
    (ha : Table C.g A b) :
    C.safe (price b) (tree (Flag.supportCode T).program)
      (.prod ((family C n).repr A) ((colors n).repr a)) :=
  C.seq (C.pair (chart C h A a ha).check (C.free rfl)) (C.free rfl)

theorem correction (h : Ready C T price) (z : Life K n) (y : Memo n)
    (ha : Table C.g z.1.1 b) :
    C.safe (price b) (tree (Flag.graftCode T).program)
      (.prod ((Shape.dLife C n).repr z) ((Shape.memo n).repr y)) := by
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.seq _ (C.free rfl)
  iterate 6 apply C.pair (C.free rfl)
  apply Runs.use _ _ (support h _ z.2.1 ha)
  apply Runs.plain
  · rfl
  · threadOut C; rfl

theorem certified (h : Ready C T price) (ho : Roots C O i)
    (hc : price (heightAt C O i) ≤ j) : GlassReady C O j T :=
  ⟨fun z hz y => C.mono (correction h z y (ho.dense hz).table) hc⟩

end Dense
end WLMI.ThreadBits
