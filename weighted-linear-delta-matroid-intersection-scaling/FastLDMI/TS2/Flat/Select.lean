import FastLDMI.TS2.Flat.Link

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Flat

open TF Dag
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le
  test test_val test_time)
open Star (unitVec)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u v w : Finset V}
    {d : Axis V} {f g r : V → K} {i j : V} {a b c : K} {n k l m o : ℕ}
    {X Y : Site V K} {P Q : List (Site V K)} {E : Engine V K} {F : Book V K n}

variable [DecidableEq K] {H : Fin n → List V} {Z y : List V} {R : List (List V)}

def select : List K → List (List V) → Pulse (Option (List V))
  | [], _ => do
    let _ ← ref true
    ref none
  | x::L, R => do
    let _ ← ref false
    let a ← ref x
    let _ ← ref L
    Pulse.inspect R (fun _ => ref none) fun y Y => do
      let b ← Pulse.fzero a
      test b (fun _ => select L Y) fun _ => do
        let t ← ref y
        ref (some t)

theorem select_cons (x : K) (L : List K) (y : List V) (Y : List (List V)) :
    (select (x::L) (y::Y)).val = if x = 0 then (select L Y).val else some y := by
  rw [select]
  simp only [bind_val,ref_val,Pulse.inspect,Pulse.fzero,test_val,decide_eq_true_eq]

theorem select_time (L : List K) (Y : List (List V)) :
    (select L Y).time ≤ 3 + L.length*20 := by
  induction L generalizing Y with
  | nil => exact Nat.le_refl 3
  | cons x L ih =>
    rw [select]
    cases Y with
    | nil =>
      simp only [bind_time,ref_time,Pulse.inspect,List.length_cons]
      omega
    | cons y Y =>
      specialize ih Y
      simp only [bind_time,bind_val,ref_time,ref_val,Pulse.inspect,Pulse.fzero,test_time,
        List.length_cons]
      split <;> omega

theorem selected (x : Fin n → K) (H : Fin n → List V) :
    let o := (select (List.ofFn x) (List.ofFn H)).val
    (o = none ∧ ∀ i, x i = 0) ∨
      ∃ i, o = some (H i) ∧ (∀ j < i, x j = 0) ∧ x i ≠ 0 := by
  induction n with
  | zero => exact Or.inl ⟨rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,select_cons]
    split
    · rename_i e
      rcases ih (fun i => x i.succ) (fun i => H i.succ) with ⟨p,b⟩|⟨i,p,b,z⟩
      · refine Or.inl ⟨p,?_⟩
        intro i; cases i using Fin.cases with
        | zero => exact e
        | succ i => exact b i
      refine Or.inr ⟨i.succ,p,?_,z⟩
      intro j m
      cases j using Fin.cases with
      | zero => exact e
      | succ j => exact b _ (Fin.succ_lt_succ_iff.mp m)
    exact Or.inr ⟨0,rfl,fun _ m => (Fin.not_lt_zero _ m).elim,by assumption⟩

end Flat

end
end FastLDMI.TS2
