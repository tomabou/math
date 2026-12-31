import Rank2.Prime.NumericFrame

/-! The explicit chart realizes a genuine transfer displacement in every frame. -/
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
namespace Numeric
open Rank2.Internal.Cut (src snk)
open Bridge
variable {y z : K} {T : Mid m K}

def point (W : Cells m K) (k : Fin m) (y : K) := y / Pulse.B W k y k

theorem solve (h : Standard W) (hs : Safe W k y)
    (hf : Framed a b (Support.all m) F G) (hw : cells F C G = W) :
    ∃ T, Resolves C (scales (spike k (point W k y))) T ∧
        Pulse.pivot F G C k (point W k y) = Site.probe y := by
  have hh : block C k k = P W k k • 1 :=
    Cut.unframe_diag hf k ((congrFun (congrFun hw k) k).trans (Pulse.scalar h k))
  have hn := hs.b k
  have he : point W k y + point W k y * P W k k * y = y := by
    unfold point
    unfold Pulse.B at *
    field_simp
  have hr : Resolves (block C k k) (Site.probe (point W k y)) (Site.probe y) := by
    rw [hh]
    constructor <;> simp only [Site.probe,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      smul_smul,←add_smul] <;> congr 1 <;> first | exact he | linear_combination he
  refine ⟨_,of_regular (Site.regular_iff.mpr hr.regular),?_⟩
  rw [Pulse.pivot,Site.little,hr.res_eq,Site.probe,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,mul_eq_one_comm.mp (hf.inv k rfl)]

theorem through (h : Standard W) (hs : Safe W k y)
    (hf : Framed a b (Support.all m) F G) (hw : cells F C G = W)
    (hr : Resolves C (scales (spike k z)) T)
    (he : Pulse.pivot F G C k z = Site.probe y) :
    ∃ F' G', Framed (moveL C T a) (moveR C T b) (Support.all m) F' G' ∧
       cells F' (advance C T) G' = raw W k y := by
  let X : Frames m K := fun i => F i * axes W k y i
  let Y : Frames m K := fun i => coords W k y i * G i
  have hl (i) : row (moveL C T a) i * F i = Pulse.endL W k y i := by
    rw [Pulse.row_displaced hr,Matrix.add_mul,Cut.frame_snk hf i,
      Pulse.endL,←hw]
    simp only [Pulse.pivot] at he
    have hu := congrArg (fun M : Mat2 K => (snk : Cut.Row K) * M * G k * block C k i * F i) he
    simp only [←Matrix.mul_assoc,Pulse.sink hf,Site.probe,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,cells] at hu ⊢
    rw [Matrix.mul_assoc _ (F k) (G k),hf.inv _ rfl,Matrix.mul_one] at hu
    rw [hu]
  have hb (i) : G i * col (moveR C T b) i = Pulse.endR W k y i := by
    rw [Pulse.right_displaced hf hr,hw,he,Pulse.right,Pulse.endR,
      Site.probe,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  refine ⟨X,Y,⟨?_,?_,?_⟩,?_⟩
  · intro i _
    unfold X Y
    rw [Matrix.mul_assoc,← Matrix.mul_assoc _ (coords _ _ _ _),inv h hs,Matrix.one_mul,hf.inv _ rfl]
  · intro i _ p
    have ht : X i * src = col (moveR C T b) i := by
      unfold X
      rw [Matrix.mul_assoc,right,← hb,hf.reduce rfl]
    simpa [src,Matrix.mul_apply] using congrArg (fun M => M p ()) ht
  · intro i _ p
    have ht : snk * Y i = row (moveL C T a) i := by
      unfold Y
      rw [← Matrix.mul_assoc,left,← hl,Matrix.mul_assoc,hf.inv i rfl,Matrix.mul_one]
    simpa [snk,Matrix.mul_apply] using congrArg (fun M => M () p) ht
  funext i j
  have ht : cells X (advance C T) Y i j =
      coords W k y i * cells F (advance C T) G i j * axes W k y j := by
    simp only [cells,X,Y,Matrix.mul_assoc]
  rw [ht,Pulse.cells_displaced hf hr,hw,he,Site.probe,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  rfl

end Numeric

end Rank2.Prime
