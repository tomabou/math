import NR15.Root.PhaseJob

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Phase
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Vault Port
variable {F : Type} [Field F] [DecidableEq F] {G R h q n m o k j : ℕ}
    {ε : ℝ} {v : View F} {y y' : Answer} {D D' : Factors F}

variable {x : Input F} {a : Batch F} {c : Check F}

def charge (ε : ℝ) (x : Input F) :=
  fee ε (actual x) +
    (if compress x.1.1 x.1.2 then fee ε (since x) else 0) +
    (if redo (inputCheck x) then
      clearFee x.2.1.1 x.1.1 x.1.2 (early x.1.1 x.1.2) x.2.1.2 (selected x) ε
      else 0)

def Fit (a : Batch F) := 0 < (cookArg a).2.1.1 ∧ (cookArg a).2.1.1 ≤ (cookArg a).2.2

theorem billed_stage (u : 0 < ε) (p : Fit (since x)) (nn : 0 < n)
    (h : charge ε x ≤ n) :
    (stage F u).Runs (x,pressed (actual x)) (selected x) n := by
  have z : (if compress x.1.1 x.1.2 then fee ε (since x) else 0) ≤ n := by
    unfold charge at h; omega
  simp only [stage,Job.toggle,selected]
  split
  next e =>
    rw [ite_eq_left e] at z
    exact ⟨since x,⟨rfl,nn⟩,pressed (since x),press_runs u _ p.1 p.2 z,⟨rfl,nn⟩⟩
  exact ⟨rfl,nn⟩

structure FitAfter (x : Input F) : Prop where
  legal : (lot x.2.1.1 x.2.1.2).1 ≤ (roster x.2.1.1 x.2.1.2).1
  wide : redo (inputCheck x) = true → early x.1.1 x.1.2 = true →
    Crossed x.1.1 x.1.2 (Port.width (selected x)) ∧ (lot x.2.1.1 x.2.1.2).1+1 ≤ x.1.1

theorem billed_after (u : 0 < ε) (p : FitAfter x) (nn : 0 < n)
    (h : charge ε x ≤ n) :
    (selectJob F u).Runs (inputCheck x) (chosenTable (inputCheck x)) n := by
  have z : (if redo (inputCheck x) then
      clearFee x.2.1.1 x.1.1 x.1.2 (early x.1.1 x.1.2) x.2.1.2 (selected x) ε else 0) ≤ n := by
    unfold charge at h; omega
  simp only [selectJob,Job.toggle,chosenTable]
  split
  next e =>
    rw [ite_eq_left e] at z
    exact ⟨request (inputCheck x),⟨rfl,nn⟩,clear_runs u p.legal (p.wide e) z⟩
  exact ⟨rfl,nn⟩

theorem billed (u : 0 < ε) (p : Fit (actual x)) (q : Fit (since x)) (f : FitAfter x)
    (h : charge ε x ≤ n) : (revise F u).Runs x (outcome x) n := by
  have b : fee ε (actual x) ≤ n := by unfold charge at h; omega
  have k := press_runs u _ p.1 p.2 b
  have n₀ := (press F u).pos k
  exact ⟨(x,pressed (actual x)),⟨rfl,k⟩,inputCheck x,⟨rfl,billed_stage u q n₀ h⟩,
    (inputCheck x,chosenTable (inputCheck x)),⟨rfl,billed_after u f n₀ h⟩,⟨rfl,n₀⟩⟩

end NR15.Root.Board.Phase
