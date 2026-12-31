import Rank2.Reference.Scalar

/-! Evaluation cost including all input-port reads, with a joint bound
on every arithmetic result. -/
set_option autoImplicit false
namespace Rank2.Reference
open Synth Run

variable {n p m L : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Data n p m K} {h : K → ℕ}

theorem scalar_ok (hs : Charge a h L) (t : Tm) :
    Meets ((scalar n p m t).run h a) (t.eval (entriesOf a 0)) (cost t) (L*cost t+2) := by
  have h₀ : Meets ((Code.lit false).run h a) 0 1 (L*0+2) :=
    ⟨rfl,le_rfl,hs (Integral.zero _).fraction⟩
  have h₁ : Meets ((Code.lit true).run h a) 1 1 (L*0+2) :=
    ⟨rfl,le_rfl,hs (Integral.one _).fraction⟩
  have hv (v : Tm) := hs (fraction _ v)
  induction t with
  | var i =>
    simp only [scalar,Tm.eval,entriesOf,cost]
    split
    · exact (Normal.fetch_ok h a _).weaken le_rfl (Nat.zero_le _)
    · exact h₀.weaken (by decide) (mono L (by decide))
  | zero => exact h₀.weaken le_rfl (mono L (Nat.zero_le _))
  | one => exact h₁.weaken le_rfl (mono L (Nat.zero_le _))
  | neg u hu =>
    have e : Arith.sub.eval (0:K) (u.eval (entriesOf a 0)) =
        (Tm.neg u).eval (entriesOf a 0) := by simp [Arith.eval,Tm.eval]
    specialize hv (.neg u)
    rw [← e] at hv ⊢
    exact Code.op_meets .sub h₀ hu (mono L (Nat.zero_le _))
      (mono L (by rw [cost];omega)) hv
  | add u v hu hv' =>
    exact Code.op_meets .add hu hv' (mono L (by rw [cost];omega))
      (mono L (by rw [cost];omega)) (hv (.add u v))
  | mul u v hu hv' =>
    exact Code.op_meets .mul hu hv' (mono L (by rw [cost];omega))
      (mono L (by rw [cost];omega)) (hv (.mul u v))
  | inv u hu =>
    have e : Arith.div.eval (1:K) (u.eval (entriesOf a 0)) =
        (Tm.inv u).eval (entriesOf a 0) := by simp [Arith.eval,Tm.eval,one_div]; exact Eq.symm
    specialize hv (.inv u)
    rw [← e] at hv ⊢
    exact Code.op_meets .div h₁ hu (mono L (Nat.zero_le _))
      (mono L (by rw [cost];omega)) hv

end Rank2.Reference
