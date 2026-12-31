import Rank2.Internal.SackRoot

/-! A dormant point is represented on a set of external vertices by
a singular row and column transformation and two offsets. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent P R Standard)
open Cut (src snk Col)
open Pulse (Rigid endL endR moved Model Chart A B)
open scoped Matrix
variable {m n : ℕ} {K : Type} [Field K]
    {W Z : Cells m K} {f p : Fin m → Fin m} {σ : Fin n → Fin m}
    {x y z r t v k l i j : Fin m}
    {s u : K} {F G : Frames m K} {g : Fin m → Cut.Row K}
    {S T : Set (Fin m)}

structure Strip (W : Cells m K) (v y : Fin m) (S : Set (Fin m))
    (J D : Mat2 K) (q : Col K) (p : Cut.Row K) : Prop where
  start : J * (src : Col K) = src
  left : (snk : Cut.Row K) * J = 0
  finish : (snk : Cut.Row K) * D = snk
  right : D * (src : Col K) = 0
  up : ∀ i ∈ S, W v i = J * W y i + q * snk
  down : ∀ i ∈ S, W i v = W i y * D + (src : Col K) * p

def Cord (W : Cells m K) (v y : Fin m) (S : Set (Fin m)) :=
  ∃ J D q p, Strip W v y S J D q p

theorem Cord.small (h : Cord W v y S) (ht : T ⊆ S) : Cord W v y T := by
  obtain ⟨J,D,q,p,h⟩ := h
  exact ⟨J,D,q,p,h.start,h.left,h.finish,h.right,
    fun i hi => h.up i (ht hi),fun i hi => h.down i (ht hi)⟩

theorem cleaned (hc : Cut.FitsCells W x y i v) :
    Cut.FitsCells (clean W) x y i v := by
  obtain ⟨a,b⟩ := Cut.fits_cells.mp hc
  rw [Cut.fits_cells]
  simp only [clean,Exchange.strip]
  exact ⟨congrArg (· - _) a,congrArg (· - _) b⟩

def L (W : Cells m K) (v y x) :=
  (P W v x - P W y x) * (H W y x)⁻¹
def N (W : Cells m K) (v y x) :=
  (R W x v - R W x y) * (H W x y)⁻¹

theorem cord (hw : Standard W) (h : H W v x = 0)
    (hc : ∀ i ∈ S, Cut.FitsCells W x y i v) : Cord W v y S := by
  let a := L W v y x
  let b := N W v y x
  let J : Mat2 K := !![1,a;0,0]
  let D : Mat2 K := !![0,b;0,1]
  let q : Col K := Cut.column (W v x 0 1 - W y x 0 1 - a * W y x 1 1) (W v x 1 1)
  let p : Cut.Row K := Cut.line (W x v 0 0) (W x v 0 1 - W x y 0 1 - b * W x y 0 0)
  have hz : W x v 1 0 = 0 := hw.noEdge h
  unfold H at h
  refine ⟨J,D,q,p,?_,?_,?_,?_,?_,?_⟩
  · ext i j; fin_cases i <;> simp [J,src,Matrix.mul_apply]
  · ext i j; fin_cases j <;> simp [J,snk,Matrix.mul_apply,Fin.sum_univ_two]
  · ext i j; fin_cases j <;> simp [D,snk,Matrix.mul_apply,Fin.sum_univ_two]
  · ext i j; fin_cases i <;> simp [D,src,Matrix.mul_apply]
  · intro i hi
    rw [(Cut.fits_cells.mp (hc i hi)).2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_two] <;>
      simp [Cut.form,J,q,Cut.column,snk,a,L,P,H,h] <;> ring
  · intro i hi
    rw [(Cut.fits_cells.mp (hc i hi)).1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Cut.form,D,p,Cut.line,src,Matrix.mul_apply,Fin.sum_univ_two,b,N,R,H,hz] <;> ring

variable {J D : Mat2 K} {q : Col K} {w : Cut.Row K}
namespace Strip
variable (h : Strip W v y S J D q w)
include h

theorem row (hi : i ∈ S) : (snk : Cut.Row K) * W v i = (snk : Cut.Row K) * q * snk := by
  rw [h.up _ hi,Matrix.mul_add,←Matrix.mul_assoc,h.left,Matrix.zero_mul,zero_add,
    ←Matrix.mul_assoc]

theorem col (hi : i ∈ S) : W i v * (src : Col K) = (src : Col K) * w * (src : Col K) := by
  rw [h.down _ hi,Matrix.add_mul,Matrix.mul_assoc,h.right,Matrix.mul_zero,zero_add]

theorem out (hi : i ∈ S) : H W v i = 0 := by
  have hh := h.row hi
  simpa [H,snk,Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun x : Cut.Row K => x () 0) hh

theorem into (hi : i ∈ S) : H W i v = 0 := by
  have hh := h.col hi
  simpa [H,src,Matrix.mul_apply] using congrArg (fun x : Col K => x 1 ()) hh

theorem low (hi : i ∈ S) (hj : j ∈ S) : R W v i = R W v j := by
  have hh := (h.row hi).trans (h.row hj).symm
  simpa [R,snk,Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun x : Cut.Row K => x () 1) hh

theorem high (hi : i ∈ S) (hj : j ∈ S) : P W i v = P W j v := by
  have hh := (h.col hi).trans (h.col hj).symm
  simpa [P,src,Matrix.mul_apply] using congrArg (fun x : Col K => x 0 ()) hh

theorem agree (hi : i ∈ S) (he : H W y i = 0) : P W v i = P W y i := by
  have hz : (snk : Cut.Row K) * (src : Col K) = 0 := by ext; simp [snk,src,Matrix.mul_apply]
  have hh : W v i * (src : Col K) = W y i * (src : Col K) := by
    rw [h.up _ hi,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,hz,Matrix.mul_zero,
      add_zero,Pulse.to_src he,Matrix.mul_smul,h.start]
  simpa [P,src,Matrix.mul_apply] using congrArg (fun x : Col K => x 0 ()) hh

end Strip
end Rank2.Internal.Sack
