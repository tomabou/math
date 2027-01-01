import FastLDMI.Audit.Queue.Pairs
import FastLDMI.TS2.Flat.Select

/-! # The first nonzero candidate

The decision reads one scalar and one pointer. The successful step
never traverses the candidate list it returns, or the remaining inputs.
-/
namespace FastLDMI.Audit.Queue
open TS2 TS2.Clock
noncomputable section

namespace First

variable {K V : Type} [Field K] [DecidableEq K] {n : ℕ}

def check (x : K) (y : List V) (skip : Unit → Pulse (Option (List V))) := do
  let b ← Pulse.fzero x
  Pulse.test b skip fun _ => do
    let t ← Pulse.ref y
    Pulse.ref (some t)

/-- One guarded unfolding using only tag inspection and the scalar test. -/
theorem guarded (L : List K) (R : List (List V)) :
    Flat.select L R =
      Pulse.inspect L (fun _ => Pulse.ref none) (fun x tail => do
        let a ← Pulse.ref x
        Pulse.inspect R (fun _ => Pulse.ref none) (fun y rest =>
          check a y (fun _ => Flat.select tail rest))) := by
  cases L with
  | nil => rfl
  | cons x L =>
    rw [Flat.select]
    apply same
    · rfl
    simp only [check,Pulse.inspect,Pulse.bind_time,Pulse.bind_val,Pulse.ref_val,Pulse.ref_time]
    omega

theorem value (x : K) (L : List K) (y : List V) (R : List (List V)) :
    (Flat.select (x::L) (y::R)).val =
      if x = 0 then (Flat.select L R).val else some y := by
  rw [guarded]
  simp only [Pulse.inspect,Pulse.bind_val,Pulse.ref_val,check,Pulse.fzero,Pulse.test_val,
    decide_eq_true_eq]

theorem step (x : K) (L : List K) (y : List V) (R : List (List V)) :
    (Flat.select (x::L) (y::R)).time =
      if x = 0 then 15 + (Flat.select L R).time else 18 := by
  rw [guarded]
  simp only [Pulse.inspect,Pulse.bind_time,Pulse.bind_val,Pulse.ref_time,Pulse.ref_val,
    check,Pulse.fzero,Pulse.test_time,decide_eq_true_eq]
  split_ifs <;> omega

theorem exact (x : Fin n → K) (H : Fin n → List V) :
    let p := Flat.select (List.ofFn x) (List.ofFn H)
    (p.val = none ∧ p.time = 15*n+3 ∧ ∀ i, x i = 0) ∨
      ∃ i, p.val = some (H i) ∧ p.time = 15*i.val+18 ∧
        (∀ j < i, x j = 0) ∧ x i ≠ 0 := by
  induction n with
  | zero => exact Or.inl ⟨rfl,rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    dsimp only
    rw [List.ofFn_succ,List.ofFn_succ,value,step]
    by_cases t : x 0 = 0
    · rw [if_pos t,if_pos t]
      obtain ⟨e,h,b⟩|⟨i,e,h,b,z⟩ :=
        ih (fun i => x i.succ) (fun i => H i.succ)
      · refine Or.inl ⟨e,by rw [h];omega,?_⟩
        intro i
        cases i using Fin.cases with
        | zero => exact t
        | succ i => exact b i
      refine Or.inr ⟨i.succ,e,by rw [h,Fin.val_succ];omega,?_,z⟩
      intro j h
      cases j using Fin.cases with
      | zero => exact t
      | succ i => exact b _ (Fin.succ_lt_succ_iff.mp h)
    rw [if_neg t,if_neg t]
    exact Or.inr ⟨0,rfl,rfl,fun _ u => (Fin.not_lt_zero _ u).elim,t⟩

end First

end
end FastLDMI.Audit.Queue
