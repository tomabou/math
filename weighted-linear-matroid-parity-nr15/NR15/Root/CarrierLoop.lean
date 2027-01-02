import NR15.Root.CarrierFee

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}
variable {S U Q : Finset I} {e : I → ℕ} {χ : I → Bool}
    {W : Flag.Sequence I F} {h : I → I} {K : Matrix I I F}
    {α : Bool} {f g : I → F} {ρ : I → ℕ} {Z : ℕ}
variable {U₀ V₀ : Grid F} {q p : ℕ} {d : Port.Factors F}
variable {C : Mem (ℕ × Wires.Result F)} {h₀ : ℕ → Finset I → Prop} {r t : ℕ}

abbrev Env (F : Type) := Book F × ℕ × Stack

def param (x : (Env F × ℕ) × Grid F) : Span F :=
  ((((x.1.1.1 x.1.2).2,(x.1.1.1 x.1.2).1),x.1.1.2),x.2)

def main (F : Type) [Field F] [DecidableEq F] : Job.Body F (Env F) (Grid F) :=
  Job.fast _ _ (quick_sweep.compose (show Fixed F (param (F:=F)) by circuit))

def aux (F : Type) [Field F] [DecidableEq F] : Job.Body F (Env F) (Grid F) :=
  Job.fast _ _ (quick_spread.compose (show Fixed F (param (F:=F)) by circuit))

variable (u : Legal e χ m Z C l k p q)
include u

theorem Legal.main (bs : Base e χ m s U₀ h₀) :
    ∃ V, Job.Trace (Carrier.main F) (C,m,s) U₀ l V (1+rate m s.1 Z p q) ∧
      Shown e χ m m h₀ C l U₀ V := by
  induction u with
  | nil => exact ⟨U₀,by simpa [rate] using
      (Job.Trace.nil (T:=Carrier.main F) (x:=(C,m,s)) (s:=U₀)),init bs⟩
  | slide _ _ ih => exact ih
  | @add l k p q S y W u v b c ih =>
    obtain ⟨V,w,g⟩ := ih
    refine ⟨_,?_,u.sweep v b bs g⟩
    rw [rate_add,← add_assoc]
    apply Job.Trace.push w
    change Carrier.sweep y k m s V = Carrier.sweep (C l).2 (C l).1 m s V ∧
      sweepFee (C l).2 m s + 1 ≤ _
    rw [v]
    exact ⟨rfl,c.sweep m s⟩

theorem Legal.aux (t : ℕ) (U₀ : Grid F) :
    ∃ V, Job.Trace (Carrier.aux F) (C,t,Stack.zero) (cutGrid m t U₀)
      l V (1+rate 0 t Z p q) ∧
      Shown e χ m t (control e m) C l U₀ V := by
  induction u with
  | nil => exact ⟨cutGrid m t U₀,by simpa [rate] using
      (Job.Trace.nil (T:=Carrier.aux F) (x:=(C,t,Stack.zero)) (s:=cutGrid m t U₀)),Carrier.start⟩
  | slide _ _ ih => exact ih
  | @add l k p q S y W u v b c ih =>
    obtain ⟨V,w,g⟩ := ih
    refine ⟨_,?_,u.spread v g⟩
    rw [rate_add,← add_assoc]
    apply Job.Trace.push w
    change Carrier.spread y k t V = Carrier.spread (C l).2 (C l).1 t V ∧
      spreadFee (C l).2 t + 1 ≤ _
    rw [v]
    exact ⟨rfl,c.spread t⟩

end NR15.Root.Carrier
