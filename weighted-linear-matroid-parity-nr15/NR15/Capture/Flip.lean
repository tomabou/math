import NR15.Capture.Row
import NR53.SpinGrade
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Capture


open NR53 Matrix Finset Module Skew NR53.Branched
open NR53.Wedge NR53.Wedge.Spin
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p n m : ℕ}
  {A : Mat F r p} {J V K : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {D : Chart.Marks F}
  {u v : Ext F (Fin n → F) →ₗ[F] F}
  {x y : Ext F (Fin n → F)} {B : Wedge.Form F (Fin n → F)}
  {z w : Fin n → F} {i j : Fin n} {L : Set (Fin n)}
local notation "Vec" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


open NR53.Wedge.Spin
variable {Y : List (Fin n)}

theorem reverse_flip (i : Fin n) (x : W) :
    cut (coord F i) (Spin.flip F i x) = Spin.flip F i (basisElt F i * x) :=
  (flip_same i x).symm

theorem inverse_flip (i : Fin n) (x : W) :
    basisElt F i * Spin.flip F i x = Spin.flip F i (cut (coord F i) x) := by
  have h := congrArg (Spin.flip F i) (flip_same i (Spin.flip F i x))
  rwa [flip_twice,flip_twice] at h

theorem off_flip (e : i ≠ j) (x : W) :
    Spin.flip F i (cut (coord F j) x) = -cut (coord F j) (Spin.flip F i x) := by
  rw [flip_apply,flip_apply,map_add,basisElt,cut_gen,cut_swap,
    show coord F j (axis F i) = 0 by simp [coord,axis,e.symm],zero_smul]
  abel

theorem single (i j : Fin n) (x : W) :
    Spin.flip F i (cut (coord F j) x) =
      -(if j = i then -(basisElt F j * Spin.flip F i x) else cut (coord F j) (Spin.flip F i x)) ∧
    Spin.flip F i (basisElt F j * x) =
      -(if j = i then -cut (coord F j) (Spin.flip F i x) else basisElt F j * Spin.flip F i x) := by
  by_cases e : j = i
  · subst j;simp only [ite_true,neg_neg,inverse_flip,flip_same,and_self]
  · rw [ite_eq_right e,ite_eq_right e]
    exact ⟨off_flip (Ne.symm e) _,flip_other (Ne.symm e) _⟩

def turn (Y : List (Fin n)) (u : Test) : Test :=
  (-1:F)^Y.length • u.comp (toggle F Y).symm.toLinearMap

theorem turn_flip (u : Test) (i : Fin n) (Y : List (Fin n)) (x : W) :
    turn (i::Y) u x = -turn Y u (Spin.flip F i x) := by
  change (-1:F)^(i::Y).length * u ((toggle F Y).symm (Spin.flip F i x)) =
    -((-1:F)^Y.length * u ((toggle F Y).symm (Spin.flip F i x)))
  simp [pow_succ]

theorem rotated (u : Test) (h : Y.Nodup) (x : W) (i : Fin n) :
    let z := (toggle F Y).symm x
    input (turn Y u) x i = (if i ∈ Y then -output u z i else input u z i) ∧
    output (turn Y u) x i = (if i ∈ Y then -input u z i else output u z i) := by
  induction Y generalizing x with
  | nil => simp [turn,input,output,toggle]
  | cons j Y ih =>
    obtain ⟨nj,g⟩ := List.nodup_cons.mp h
    obtain ⟨a,b⟩ := ih g (Spin.flip F j x)
    obtain ⟨e,f⟩ := single j i x
    unfold input output at *
    dsimp only at *
    rw [turn_flip,turn_flip,e,f,map_neg,map_neg,neg_neg,neg_neg]
    change _ = (if i ∈ j::Y then -u (basisElt F i * (toggle F Y).symm (Spin.flip F j x))
      else u (cut (coord F i) ((toggle F Y).symm (Spin.flip F j x)))) ∧
      _ = (if i ∈ j::Y then -u (cut (coord F i) ((toggle F Y).symm (Spin.flip F j x)))
      else u (basisElt F i * (toggle F Y).symm (Spin.flip F j x)))
    by_cases v : i = j
    · subst i
      simp only [ite_eq_right nj] at a b
      simp only [ite_true,List.mem_cons,and_self,true_or,map_neg,b,a]
    · simp only [List.mem_cons,v,false_or,ite_false]
      exact ⟨a,b⟩

end NR15.Capture
