import FastLDMI.Blocking.Pipe.Scalar.OutwardTime

/-! Each delayed scalar belongs to a newly reserved class. The potential counts already occupied rows. -/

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

theorem outward_cost (o : Arms.Dag.Order I) (δ : ℕ)
    (p : Partition A S L (fiber (L \ S) φ)) (e : Pipe.Fits A S L aPlan)
    (g : Covers (fiber (L \ S) φ) aPlan) (s : Sealed (fiber (L \ S) φ) M) :
    (outward o δ A (L \ S) φ aPlan M).cost + M.card*(25*(δ+1)) ≤
    1000*(o.axis.len+1)*words aPlan + Fintype.card I*(25*(δ+1)) := by
  induction e generalizing M with
  | @base i j =>
    rw [words,Nat.mul_one]
    exact Nat.add_le_add (outward_base o δ A (L \ S) M φ i j)
      (Nat.mul_le_mul_right _ (card_le_univ M))
  | @add i q _ _ ih =>
    have h := outward_add o δ A (L \ S) M φ i q
    have t := ih g s
    rw [words,Nat.mul_add _ 1,Nat.mul_one]
    omega
  | @put U H r x q d _ _ ih =>
    have h := outward_put o δ A (L \ S) M φ U H x q
    rw [words,Nat.mul_add _ 1,Nat.mul_one]
    split at h
    next a =>
      have t := ih g.2 s
      omega
    next a =>
      have k := (p.split d.sub g.1 s).resolve_left a
      have t := ih g.2 (p.seal d.sub s)
      rw [card_union_of_disjoint k.symm, Nat.add_mul] at t
      omega

def recover (o : Arms.Dag.Order I) (δ : ℕ) (A : I → I → K)
    (T : Finset I) (φ : I → I) (q : Plan I K) :=
  let i := inward o T φ q
  let z := invoke (clearCode K o.axis) ()
  let v := outward o δ A T i.value q z.value
  Result.mk v.value (callWith 4+i.cost+callWith 1+z.cost+callWith 7+v.cost+produce 1)

theorem recover_correct (sorted : SortedRows o) (t : Guide A S L)
    (p : Palette A S L φ) (u : Won A S L x y U aPlan) :
    Prize A S L x y (recover o δ A (L \ S) φ aPlan).value U := by
  obtain ⟨P,_,_,d,h⟩ := u.solution t p
  simpa only [recover,inward_value,invoke_value,outward_value sorted t.upper d] using h

end RestorePlan

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
