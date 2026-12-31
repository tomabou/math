import Rank2.Internal.PulseFactor

/-! Convert a regular one-site displacement and any two frames to a model. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}

def pivot (F G : Frames m K) (C : Mid m K) (k : Fin m) (x : K) :=
   G k * Site.little (block C k k) x * F k

theorem pivot_ok (hf : Framed a b (Support.all m) F G)
    (hr : Resolves C (scales (spike k x)) S) :
    Resolves (cells F C G k k) (Site.probe x) (pivot F G C k x) :=
  conjugate (of_regular (Site.regular_iff.mp hr.regular)) (hf.inv k rfl)

theorem col_displaced (hr : Resolves C (scales (spike k x)) S) (b : Right m K) (i) :
    col (moveR C S b) i =
      col b i + block C i k * Site.little (block C k k) x * col b k := by
  rw [Site.solve_eq hr,Site.lift,moveR,col_eq,Matrix.mul_add,col_eq,block_eq,col_eq]
  simp only [block_eq,Matrix.mul_assoc]

theorem row_displaced (hr : Resolves C (scales (spike k x)) S) (a : Left m K) (i) :
    row (moveL C S a) i =
      row a i + row a k * Site.little (block C k k) x * block C k i := by
  rw [Site.solve_eq hr,Site.lift,moveL,row_eq,Matrix.add_mul,row_eq,row_eq,block_eq]
  simp only [block_eq,Matrix.mul_assoc]

theorem cells_displaced (hf : Framed a b (Support.all m) F G)
    (hr : Resolves C (scales (spike k x)) S) (i j) :
    cells F (advance C S) G i j = cells F C G i j +
      cells F C G i k * pivot F G C k x * cells F C G k j := by
  unfold cells pivot
  rw [Star.displaced hr,Matrix.mul_add,Matrix.add_mul]
  simp only [←Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (F k) (G k),hf.inv k rfl,Matrix.mul_one,
    Matrix.mul_assoc _ (F k) (G k),hf.inv k rfl,Matrix.mul_one]

theorem source (hf : Framed a b (Support.all m) F G) (i) : F i * src = col b i := by
  rw [←Cut.frame_src hf i,←Matrix.mul_assoc,hf.inv i rfl,Matrix.one_mul]

theorem sink (hf : Framed a b (Support.all m) F G) (i) : snk * G i = row a i := by
  rw [←Cut.frame_snk hf i,Matrix.mul_assoc,hf.inv i rfl,Matrix.mul_one]

theorem right_displaced (hf : Framed a b (Support.all m) F G)
    (hr : Resolves C (scales (spike k x)) S) (i) :
    G i * col (moveR C S b) i = right (cells F C G) k (pivot F G C k x) i := by
  rw [col_displaced hr,Matrix.mul_add,Cut.frame_src hf,right,cells,pivot,
    Matrix.mul_assoc _ (_ * F k) src,Matrix.mul_assoc _ (F k) src,source hf]
  simp only [←Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (F k) (G k),hf.inv k rfl,Matrix.mul_one]

theorem left_displaced (hf : Framed a b (Support.all m) F G)
    (hr : Resolves C (scales (spike k x)) S) (hw : Standard (clean (cells F C G))) (i) :
    row (moveL C S a) i * F i =
      endL (clean (cells F C G)) k (step (cells F C G) k x) i := by
  have hy : (snk : Row K) * (src : Col K) = 0 := by ext; simp [snk,src,Matrix.mul_apply]
  rw [row_displaced hr,Matrix.add_mul,Cut.frame_snk hf,endL,clean,Matrix.mul_sub,
    ←Matrix.mul_assoc _ src, hy,Matrix.zero_mul,sub_zero,← Matrix.smul_mul,
    ←resolveL hw (pivot_ok hf hr),pivot,cells]
  simp only [←Matrix.mul_assoc,sink hf]
  rw [Matrix.mul_assoc _ (F k) (G k),hf.inv k rfl,Matrix.mul_one]

theorem realize (hf : Framed a b (Support.all m) F G)
    (hr : Resolves C (scales (spike k x)) S) (hw : Standard (clean (cells F C G)))
    (hf' : Framed (moveL C S a) (moveR C S b) (Support.all m) F' G') :
    Model (clean (cells F C G)) (cells F' (advance C S) G') k
      (step (cells F C G) k x) (ratio (cells F C G) k x) := by
  have h := pivot_ok hf hr
  let X := fun i => G i * F' i
  let Y := fun i => G' i * F i
  have hi (i) : X i * Y i = 1 := by
    rw [show X i = G i * F' i from rfl,show Y i = G' i * F i from rfl,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (F' i),hf'.inv i rfl,Matrix.mul_one,mul_eq_one_comm.mpr (hf.inv i rfl)]
  have he (i) : X i * src = right (cells F C G) k (pivot F G C k x) i := by
    rw [show X i = G i * F' i from rfl,Matrix.mul_assoc,source hf',right_displaced hf hr]
  refine ⟨X,Y,(fun i => feed (cells F C G) k x i * X i),open_ratio hw h,hi,?_,?_,?_⟩
  · intro i; rw [he,resolveR hw h]
  · intro i; unfold Y
    rw [←Matrix.mul_assoc,sink hf',left_displaced hf hr hw]
  · intro i j
    have hs : cells F' (advance C S) G' i j = Y i * cells F (advance C S) G i j * X j := by
      unfold Y X cells
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ (F i) (G i),hf.inv i rfl,Matrix.mul_one,
        Matrix.mul_assoc _ (F j) (G j),hf.inv j rfl,Matrix.mul_one]
    rw [hs,cells_displaced hf hr,cell hw h,Matrix.mul_add,Matrix.add_mul,
      ←Matrix.mul_assoc _ (right _ _ _ _),← he,←Matrix.mul_assoc (Y i) (X i),
      mul_eq_one_comm.mp (hi i),Matrix.one_mul,Matrix.mul_assoc _ (feed _ _ _ _)]

end Rank2.Internal.Pulse
