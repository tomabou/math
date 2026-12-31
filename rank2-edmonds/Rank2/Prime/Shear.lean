import Rank2.Prime.Turn

/-! Transporting a local coordinate change to the original transfer. -/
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

open Cut (src snk line column)

def shear (x : K) : Mat2 K := cell 1 x 0 1

theorem shear_inv (x : K) : shear x * shear (-x) = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [shear,cell,Matrix.mul_apply,Fin.sum_univ_two]

def skewF (F : Frames m K) (r : Fin m → K) : Frames m K := fun i => F i * shear (r i)
def skewG (G : Frames m K) (r : Fin m → K) : Frames m K := fun i => shear (-r i) * G i

theorem shear_framed (hf : Framed a b (Support.all m) F G) (r : Fin m → K) :
    Framed a b (Support.all m) (skewF F r) (skewG G r) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [skewF,skewG,← Matrix.mul_assoc,Matrix.mul_assoc (F i) (shear _),
      shear_inv,Matrix.mul_one,hf.inv _ hi]
  · intro i hi p
    simp [skewF,shear,cell,Matrix.mul_apply,Fin.sum_univ_two,hf.input i hi]
  · intro i hi p
    simp [skewG,shear,cell,Matrix.mul_apply,Fin.sum_univ_two,hf.output i hi]

theorem turn_eq (W : Cells m K) (f g r : Fin m → K) (i j : Fin m) :
    shear (-r i) * W i j * shear (r j) - src * line (-f j) (-g j)
        - column (g i) (-f i) * snk = turn W f g r i j := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [turn,shear,cell,src,snk,line,column,H,P,Q,R] <;> ring

theorem at_turn (hf : Framed a b (Support.all m) F G) (C : Mid m K)
    (f g r : Fin m → K) : ∃ D : Mid m K,
    cells (skewF F r) D (skewG G r) = turn (cells F C G) f g r ∧
    ∀ s t, Vanishes a D b s t ↔ Vanishes a C b s t := by
  let u := fun i => line (-f i) (-g i)
  let v := fun i => column (g i) (-f i)
  refine ⟨Cut.closed a C b (Cut.loadRow (skewG G r) u) (Cut.loadCol (skewF F r) v),?_,
    fun _ _ => Cut.feedback ..⟩
  funext i j
  rw [Cut.cells_closed (shear_framed hf r),←turn_eq]
  simp only [cells,skewF,skewG,Matrix.mul_assoc,u,v]

theorem Sound.back (h : Sound (turn W f g r)) : Sound W := by
  intro a C b F G hf he
  obtain ⟨D,hu,hv⟩ := at_turn hf C f g r
  rw [he] at hu
  exact (hv _ _).mp (h (shear_framed hf r) hu)

theorem Sound.changed (h : Sound W) (f g r : Fin m → K) : Sound (turn W f g r) :=
  Sound.back (f := -f) (g := -g+f*r) (r := -r) (by rw [turn_undo]; exact h)

end Rank2.Prime
