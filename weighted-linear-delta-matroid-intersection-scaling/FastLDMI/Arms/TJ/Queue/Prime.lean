import FastLDMI.Arms.TJ.Queue.Project

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable {W : List (Label (Idx A I) K)} {Y : Label (Idx A I) K}
    {U : Finset (Idx A I)} {φ : Idx A I → Idx A I} {n : ℕ}
    {ρ : I → K} {o : Order (Idx A I)} {omitAt : ℕ → Bool}

variable {F : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

variable [DecidableEq K]

/-- Tabulate activity with short circuit on the always lit start
positions. No row of an artificial start needs a scan. -/
def flash (o : Order (Idx A I)) (π : A → V) (J : V → Board I K) (H : I → I → K) :
    Measured (Finset (Idx A I)) :=
  let C := feed π J H
  let L := o.axis.indices
  ⟨univ.filter (fun i => (decide (C.1 i ≠ 0) || L.any (fun j => decide (C.2 i j ≠ 0)))),
    steps [
      .read,.read,.write,.read,.jump,.write,.write] +
      L.length*steps [
      .read,.jump,.read,.read,.jump,.read,.write,.write,.write,.write] +
      (Fintype.card I)*L.length*steps [
      .read,.jump,.read,.read,.jump,.read,.jump,.jump,.write,.write]⟩

theorem flash_eq :
    (flash o π J H).result = lights (feed π J H) := by
  ext i
  simp [flash,lights,o.axis.contains]

/-- Install the source prefix, physical index addresses, unified color,
symbolic references and a mapped tag list. -/
def startup (o : Order (Idx A I)) (T : List (I × I)) :=
  steps [
      .read,.read,.jump,.read,.read,.write,.read,.write,.write] + o.axis.len*steps [
      .read,.read,.jump,.write,.write,.read,.read,.jump,.write,.write,
      .read,.read,.add,.write,.write,.read,.read,.jump,.write,.write,
      .read,.read,.jump,.write,.write,.read,.read,.jump,.write,.write,
      .read,.read,.jump,.write,.write] +
  T.length*steps [
      .read,.read,.jump,.read,.read,.jump,.write,.write,.read,.read,
      .jump,.write,.write]

theorem init_le (u : T.length ≤ Fintype.card I) :
    startup o T + (flash o π J H).time ≤
      100*(Fintype.card I+1)*(Fintype.card I+1+Fintype.card A) := by
  simp only [startup,flash,steps,List.length_cons,List.length_nil,
    Axis.length_eq,show o.axis.indices.length = _ from o.axis.length_eq,card]
  ring_nf
  omega

end Queue

end
end FastLDMI.Arms.TJ
