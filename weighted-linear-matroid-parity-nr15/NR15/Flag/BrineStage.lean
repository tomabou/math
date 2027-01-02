import NR15.Flag.TorchPhase
import NR15.Flag.RibbonEmit
import NR15.Flag.PulsePale
import NR15.Flag.RibbonPay
/-! Producing the two constant-pivot programs and their masked
physical event from the same input as the batched white transfer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Brine
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered NR15.Flag.Ordered.Pale NR15.Flag.Ordered.Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Tier NR53.Phys.Bands


abbrev Order (F : Type) := Request F × Torch.Page F × ℤ
abbrev Yield (F : Type) := Batch.Output F × Sluice.Entry F

def command (w : Request F) : Pale.Transfer F :=
  (w.1.2.1.1,w.1.2.1.2,trial w,Slip.low w.1.1,ceiling w.1.1)
def frames (q : Pale.Transfer F) : Torch.Pair F :=
  (Ribbon.make (Pale.script q false),Ribbon.make (Pale.script q true))
def assemble (w : Order F) (y : Torch.Pair F) : Torch.Issue F :=
  (((w.2.1,w.1.2.1),w.1.2.2.2),w.2.2,w.1.1.2.1.2,y)
def entry (w : Order F) := Torch.issue (assemble w (frames (command w.1)))
def result (w : Order F) : Yield F := (Slip.issue (job w.1),entry w)

def cost (w : Order F) :=
  1 + Bundle.count w.1.1.2.1.1 + capCost w.1 + Slip.weight (job w.1) +
    (Torch.seats w.2.1).1

theorem paid_command {w : ι → Request F} (b : Budget T)
    (size : ∀ i, (Bundle.count (w i).1.2.1.1:ℝ) ≤ T i) :
    Paid F w (command ∘ w) T := by
  have low : Fixed F (Slip.low (F:=F)) :=
    Slip.fixed_wage Fixed.var (show Fixed F Slip.lastDepth by circuit) (show Fixed F Slip.head by circuit)
  have u := (Fixed.var (F:=F)).paid w b
  exact u.fst.snd.fst.fst.pair (u.fst.snd.fst.snd.pair ((paid_trial b size).pair
    (u.fst.fst.seq ((low.pair fixed_ceiling).paid _ b))))

theorem paid_frames {w : ι → Pale.Transfer F} (b : Budget T)
    (size : ∀ i, (Bundle.count (w i).1:ℝ) ≤ T i) :
    Paid F w (frames ∘ w) T := by
  have y (c : Bool) : Paid F w (fun i => Ribbon.make (Pale.script (w i) c)) T :=
    ((show Fixed F (fun x : Pale.Transfer F => Pale.script x c) by
       cases c <;> circuit).paid w b).seq (Ribbon.paid_make b size)
  exact (y false).pair (y true)

theorem paid {w : ι → Order F} (b : Budget T)
    (e : ∀ i, (cost (w i):ℝ) ≤ T i) : Paid F w (result ∘ w) T := by
  have size (i) : (Bundle.count (w i).1.1.2.1.1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (show Bundle.count (w i).1.1.2.1.1 ≤ cost (w i) by unfold cost;omega)).trans (e i)
  have cap (i) : (capCost (w i).1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (show capCost (w i).1 ≤ cost (w i) by unfold cost;omega)).trans (e i)
  have weight (i) : (Slip.weight (job (w i).1):ℝ) ≤ T i :=
    (Nat.cast_le.mpr (show Slip.weight (job (w i).1) ≤ cost (w i) by unfold cost;omega)).trans (e i)
  have seats (i) : ((Torch.seats (w i).2.1).1:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (e i)
  have u := (Fixed.var (F:=F)).paid w b
  have f := u.fst.seq (paid_job b size cap)
  have y := (u.fst.seq (paid_command b size)).seq (paid_frames b size)
  have h := (u.pair y).thenFixed
    (show Fixed F (fun z : Order F × Torch.Pair F => assemble z.1 z.2) by circuit) b
  exact (f.seq (Slip.paid_issue b weight)).pair (h.seq (Torch.paid_issue b seats))

end NR15.Flag.Aux.Brine

