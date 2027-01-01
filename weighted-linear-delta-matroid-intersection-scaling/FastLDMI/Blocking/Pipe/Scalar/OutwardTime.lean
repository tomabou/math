import FastLDMI.Blocking.Pipe.Scalar.OutwardValue

/-! Unroll one charged iteration. The only term depending on delayed arithmetic is the actual candidate count. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace RestorePlan
variable {δ : ℕ} {ρ : I → K} {aPlan : Plan I K} {M P₀ P₁ : Finset I}

variable (o : Arms.Dag.Order I) (δ : ℕ) (A : I → I → K) (T M : Finset I) (φ : I → I)

theorem outward_base (i j : I) :
    (outward o δ A T φ (.base i j) M).cost ≤ 1000*(o.axis.len+1) := by
  let z := invoke (clearCode K o.axis) ()
  have y := invoke_time (clearCode K o.axis) ()
  have u := takeRow_time i M z.value
  have v := takeRow_time j M (takeRow i M z.value).value
  dsimp only [z] at u v
  simp only [outward]
  scalar_charges

theorem outward_add (i : I) (q : Plan I K) :
    (outward o δ A T φ (.add i q) M).cost ≤
      1000*(o.axis.len+1)+(outward o δ A T φ q M).cost := by
  have y := takeRow_time i M (outward o δ A T φ q M).value
  simp only [outward]
  scalar_charges

theorem outward_put (U H : Finset I) (x : I → K) (q : Plan I K) :
    (outward o δ A T φ (.put U H x q) M).cost ≤
      1000*(o.axis.len+1)+
      if whole (fiber T φ) U ⊆ M then (outward o δ A T φ q M).cost
      else (outward o δ A T φ q (M ∪ whole (fiber T φ) U)).cost+
          (whole (fiber T φ) U).card*(25*(δ+1)) := by
  let C := whole (fiber T φ) U
  have y := collect_time (o:=o) (T:=T) (φ:=φ) (U:=U) K
  have z := contained_time C M o.axis.indices
  have e : o.axis.indices.length = o.axis.len := rfl
  simp only [outward,collect_whole,contained_axis,invoke_value]
  split
  · dsimp only [C] at z
    scalar_charges
  have l := invoke_time (overlapCode K o.axis) (C,H)
  have r := pathRun_cost o δ A (C ∩ H) x
  have w := invoke_time (sharedCode K o.axis) (M,C)
  have t := invoke_time (sharedCode K o.axis)
    ((outward o δ A T φ q (M ∪ C)).value,(pathRun o δ A (C ∩ H) x).value)
  have b := Nat.mul_le_mul_right (25*(δ+1)) (card_le_card (inter_subset_left (s₁:=C) (s₂:=H)))
  dsimp only [C] at z l r w t b
  scalar_charges

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
