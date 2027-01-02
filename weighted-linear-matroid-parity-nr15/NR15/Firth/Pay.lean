import NR15.Firth.Ticket
import NR15.Firth.Gear
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Firth

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Branched
open NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Postorder NR53.Postorder.Split
open NR53.Postorder.Split.Pages.Compressed NR53.Phys.Reader.Collect.Balance
open NR53.Phys.Reader.Collect.Splitter (probe_thin)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {a : I → Branched.Sheet F} {m N H D R : I → ℕ} {T : I → ℝ}
  {u : Branched.Sheet F} {n c h k : ℕ} {t : ℝ}
variable {s : ℕ}


variable {δ : ℝ} {K Q : I → ℕ} {B : I → ℝ} {X : I → Grid F}
variable (u₀ : 0 < δ) (τ : ∀ i, Ticket δ (a i) (N i) (H i) (K i) (Q i) (T i))
    (x : I → Grid F)
include u₀ τ

theorem paid :
    Paid F (fun i => (Restart.limited (a i),H i,x i))
      (fun i => route (H i) (a i) (x i)) T := by
  choose B G e c using fun i => (τ i).grant
  have s := (handles (fun i => (τ i).correct) (fun i => (e i).compile)).mono c
  have k := Paid.input (F:=F) (a:=fun i => (Restart.limited (a i),H i,x i)) (T:=T)
  have b := k.fst.seq s
  have v := Arch.paid _ (fun i => raw (H i) (a i) (x i)) _ H K u₀ (fun i => (τ i).ends)
  exact (b.fst.pair ((paid_raw u₀ τ x).pair b.snd)).seq
    (v.mono (fun i => (e i).pivot.trans (c i)))


end NR15.Firth
