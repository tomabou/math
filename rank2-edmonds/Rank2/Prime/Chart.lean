import Rank2.Prime.Ray

/-! Choose coordinates at the moved center which specialize to the old frame. The required denominators are nonzero at the original center. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

def down (G : Frames m K) (b : Right m K) (i : Fin m) :=
  (G i * col b i) 0 ()

def across (F : Frames m K) (a : Left m K) (i : Fin m) :=
  (row a i * F i) () 1

def tilted (F : Frames m K) (a : Left m K) (b : Right m K) : Frames m K := fun i =>
  Matrix.of fun p q => if q=0 then b (i,p) () else F i p 1 / across F a i

def dual (G : Frames m K) (a : Left m K) (b : Right m K) : Frames m K := fun i =>
  Matrix.of fun p q => if p=0 then G i 0 q / down G b i else a () (i,q)

theorem orthogonal (hf : Framed a b s F G) (hi : s i = true) :
    (G i * F i) 0 1 = 0 := by
  rw [mul_eq_one_comm.mp (hf.inv _ hi)]
  simp

theorem frame_tilt {a' : Left m K} {b' : Right m K}
    (hi : ∀ i, s i = true → (G i * F i) 0 1 = 0)
    (hl : ∀ i, s i = true → direct a' b' i = 0)
    (hd : ∀ i, s i = true → down G b' i ≠ 0)
    (hu : ∀ i, s i = true → across F a' i ≠ 0) :
    Framed a' b' s (tilted F a' b') (dual G a' b') := by
  refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  intro i h
  have hz := hi i h
  have hh := hl i h
  have hx := hd i h
  have hy := hu i h
  simp only [down,across,direct,Matrix.mul_apply,Fin.sum_univ_two,col_apply,row_apply] at *
  apply mul_eq_one_comm.mp
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [dual,tilted,down,across,Matrix.mul_apply,Fin.sum_univ_two,hh]
  · field_simp
  · field_simp
    simp [hz]
  · field_simp

theorem frame_down (hf : Framed a b s F G) (hi : s i = true) : down G b i = 1 :=
  hf.inputs hi 0

theorem frame_across (hf : Framed a b s F G) (hi : s i = true) : across F a i = 1 := by
  have ht := mul_eq_one_comm.mp (hf.inv i hi)
  have h := congrArg (fun M : Mat2 K => M 1 1) ht
  simpa [across,Matrix.mul_apply,hf.output i hi] using h

end Rank2.Prime
