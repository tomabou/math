import NR15.Bar.Process
import NR15.Press.Exchange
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


abbrev shelf (a : Branched.Sheet F) := Branched.start a.1 0
abbrev tale (a : Branched.Sheet F) := a.2.2

def Measures (a : Branched.Sheet F) := a.2.1.1.2.2 = a.1.1.1.1.1.1

theorem thinUses {κ : Replace.Packet F} {z : Mem (Pile F)} (u : Uses n κ z) :
    Uses n κ (fun i => Uncut.thinPile (z i)) := by
  obtain ⟨q,b,d⟩ := u
  refine ⟨q,b,fun i => ?_⟩
  rw [probe_thin]
  exact d i

theorem thinReady (a : Measures u)
    (e : Bar.Grant n (shelf u) (tale u) c h k t) :
    readThin (Restart.sparseInput u) = thin (operand n (shelf u) (tale u)) := by
  rw [← e.read.width]
  unfold readThin Restart.sparseInput Restart.normInput
  dsimp only
  rw [a]
  rfl

variable (me : ∀ i, Measures (a i)) (z : ∀ i, Bar.Grant (m i) (shelf (a i)) (tale (a i))
    (N i) (H i) (D i) (T i))
  (p : Paid F (fun i => Restart.limited (a i)) (fun i => Restart.sparseInput (a i)) T)
include me z p

set_option maxHeartbeats 1200000 in
theorem pay_raw : Paid F (fun i => Restart.limited (a i))
    (fun i => pressed (m i) (shelf (a i)) (tale (a i))) T := by
  have b := (p.thenFixed fixed_readThin (fun i => (z i).one)).congr
    (fun i => thinReady (me i) (z i))
  have e := b.pair Paid.input.fst.snd
  have y := Canvas.paid (N:=N) (H:=H)
    (fun i => operand (m i) (shelf (a i)) (tale (a i))) (fun _ => [])
    (fun i => Canvas.open_input (z i).read.valid)
    (fun i => (Restart.limited (a i)).1.2) D (M:=fun i => Roll.depth (Roll.layer (shelf (a i))))
    (fun i => thinUses (z i).read.uses) (fun i j q => (z i).read.limit j q) (fun i => (z i).parts)
  have t : Paid F (fun i => Restart.limited (a i))
      (fun i => (prior (m i) (shelf (a i)) (tale (a i))).1) T := by
    apply p.fst.snd.congr
    intro i
    rw [← (z i).read.width]
    rfl
  exact t.pair (e.seq (y.mono (fun i => (z i).bill)))


end NR15.Firth
