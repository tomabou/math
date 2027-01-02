import NR15.Root.DisplayKeep
import NR15.Balance.Lifting

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} {u : Flag.Note I F}
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

variable {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}
    (y₀ : Scene R V (logical K e (incoming e)) (terminal K e (ends true))
      (terminal K e (ends false)) (Gate.rows B) (Gate.cols B) (Gate.axis B D)
      (Gate.leftOf B D τ j) (Gate.rightOf B D τ j) H r)
include y₀

theorem denied_iff (p : Gate.Settled B D mask) :
    Gate.denied B D τ j ↔ ∀ Q ⊆ R, ¬ Hall.test K V e ends (incoming e) Q := by
  have h := y₀.equivalent (Pipe.lit p)
  simpa only [Gate.denied,Gate.task,Hall.test,not_exists,not_and] using not_congr h

theorem trimmed (p : Gate.Settled B D mask) :
    let b' := Gate.keep B mask
    let L := Gate.rows b' ∩ plus r H ∩ H
    Gate.rows b' ∩ plus r H = plus r L ∧
      Slice R V (logical K e (incoming e)) (terminal K e (ends true))
        (terminal K e (ends false)) (Gate.rows b') (Gate.cols b') (Gate.axis b' D)
        (Gate.leftOf b' D τ j) (Gate.rightOf b' D τ j) L r := by
  intro b' L
  have h : Gate.cols B ∩ Gate.rows b' = Gate.cols b' := by
    ext i
    rw [mem_inter,Gate.col,Gate.col]
    exact ⟨fun x => ⟨x.2,x.1.2⟩,fun x => ⟨⟨p.mem x.1,x.2⟩,x.1⟩⟩
  have u := y₀.launch (C:=Gate.axis b' D) (v₀:=Gate.leftOf b' D τ j)
    (v₁:=Gate.rightOf b' D τ j) (Pipe.lit p)
    (fun _ m _ t => p.eq (h.subset m) t)
    (fun _ k => p.endpoints k _ _) (fun _ k => p.endpoints k _ _)
  rw [h] at u
  exact u

theorem best (p : Gate.Settled B D mask)
    (q : Best (Gate.rows (Gate.keep B mask)) (Gate.task (Gate.keep B mask) D τ j) P) :
    let b' := Gate.keep B mask
    let L := Gate.rows b' ∩ plus r H ∩ H
    let Q := P ∩ L
    P = plus r Q ∧ Best R (Hall.test K V e ends (incoming e)) Q ∧ Q ⊆ L :=
  (trimmed y₀ p).2.best q

end NR15.Root.Display
