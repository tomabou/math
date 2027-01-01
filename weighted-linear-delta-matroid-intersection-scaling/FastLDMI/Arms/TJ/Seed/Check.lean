import FastLDMI.Arms.TJ.Seed.Source

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Seed

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {X : Site V K} {L P R : List (Site V K)} {u v b : Finset V}
    {i j : V} {Q : V → ℤ}
open Shield

variable [DecidableEq K]

open Coordinates

def scan (B : Matrix V V K) (X : Site V K) (l : List V) (j : V) : Measured Bool :=
  ⟨decide (j ∉ X.zone) && l.all (fun i => decide (X.normal i = 0 ∨ B i j ≠ 0)),
    steps [
      .read,.read,.jump,.write,.write] +
    l.length*steps [
      .read,.read,.jump,.read,.read,.jump,.jump,.write,.write,.read,
      .jump,.jump]⟩

def check (d : Axis V) (B : Matrix V V K) (s : Finset V) (X : Site V K) :
    Measured Bool :=
  let y := scan B X (order d X.zone)
  let l := order d s
  ⟨l.any (fun j => (y j).result),steps [
      .read,.read,.write,.write] +
    l.length*(steps [
      .read,.read,.jump,.write,.write] + (y X.pivot).time)⟩

theorem check_spec : (check d B s X).result = true ↔ Outside B s X := by
  simp only [check,scan,List.any_eq_true,List.all_eq_true,mem_order,Bool.and_eq_true,
    decide_eq_true_eq,Outside]
  apply exists_congr
  intro j
  simp only [or_iff_not_imp_left,not_not]

def substitute (d : Axis V) (D : Finset V) (X : Site V K) : Measured (Site V K) :=
  let l := order d X.zone
  let x := (l.find? (fun i => decide (i ∉ D))).getD X.pivot
  ⟨singletonSite K X.zone x,steps [
      .read,.read,.jump,.jump,.write,.write,.read,.write,.write,.write] +
    l.length*steps [
      .read,.read,.jump,.write,.read,.jump,.write,.read,.jump,.write,
      .write]⟩

def normalize (d : Axis V) (B : Matrix V V K) (s D : Finset V) (X : Site V K) :
    Measured (Site V K) :=
  let z := check d B s X
  let y := substitute d D X
  ⟨if z.result then X else y.result, z.time+y.time+steps [
      .read,.read,.jump,.write]⟩

theorem normalize_time :
    (normalize d B s D X).time ≤ 40*(s.card+1)*(X.zone.card+1) := by
  simp only [normalize,check,scan,substitute,length_order,steps,List.length_cons,List.length_nil]
  ring_nf
  omega

theorem normalize_eq (e : Outside B s X) :
    (normalize d B s D X).result = X := by simp [normalize,check_spec,e]

end Seed

end
end FastLDMI.Arms.TJ
