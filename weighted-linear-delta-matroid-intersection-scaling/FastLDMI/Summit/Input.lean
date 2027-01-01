import FastLDMI.Global.Marked.Family
import FastLDMI.Forward.Chart
import FastLDMI.Hill.Main

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Summit
open Polar Arbor Global Global.Marked Pulse
noncomputable section
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A : Mat (Axes T I) K} {y : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G H : Square T I K}
    {N M u R τ β fee n : ℕ} {kern : MM.Kernels} {v : Axis (Axes T I)}
    {t : Finset T} {d : Finset I}
    {ε b c : ℝ} {m i : ℕ} {data : Label m i}


def flip (v : Axis (Axes T I)) (q : Pay T I) (D : Finset (Axes T I)) :=
  tab v fun i => do
    let a ← Pulse.read q i
    let b ← bit D i
    test b (fun _ => intNeg a) (fun _ => ref a)

def pairs (v : Axis (Axes T I)) :=
  tab v fun i => view i (fun j => ref (inl j : Axes T I))
    fun a => view a (fun j => ref (inr (inr j))) (fun j => ref (inr (inl j)))

def all (v : Axis (Axes T I)) := mask v fun _ => ref true

theorem pairs_ok (v : Axis (Axes T I)) :
    (pairs v).val = mate ∧ (pairs v).time ≤ 4 + v.len * 11 := by
  constructor
  · ext i
    rcases i with _|(_|_) <;> rfl
  apply tab_le (n:=7)
  rintro (i|i|i) <;> simp only [Pulse.view,Sum.elim_inl,Sum.elim_inr,ref_time] <;> decide

theorem all_ok (v : Axis (Axes T I)) :
    (all v).val = univ ∧ (all v).time ≤ 4 + v.len * 5 := by
  constructor
  · ext i; simp [all,mask_val]
  apply mask_le (n:=1)
  intro i; exact le_rfl

theorem flip_ok (v : Axis (Axes T I)) (F : Chart T I K) (A : Mat (Axes T I) K) (t : Finset T)
    (d : Finset I) :
    (flip v (plant F).pay (axes t d)).val = (plant (F.forward A t d 0)).pay ∧
      (flip v (plant F).pay (axes t d)).time ≤ 4+v.len*16 := by
  constructor
  · ext i
    rcases i with i|(i|i) <;>
      simp [flip,tab_val,Pulse.read,bit,test_val,intNeg,plant,Chart.forward,LDMI.change]
  apply tab_le (n:=12)
  intro i
  simp only [bit,Pulse.read,bind_time,test_time,ref_time,intNeg]
  split <;> decide


end
end FastLDMI.Summit
