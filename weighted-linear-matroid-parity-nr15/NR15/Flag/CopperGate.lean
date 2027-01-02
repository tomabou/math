import NR15.Flag.CopperBill
import NR15.Flag.RotorMake
import NR15.Flag.PulseHeavy
/-! A single numerical activation produces both colour variants
from the same wire answer and the original unmasked trial. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Copper
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered NR15.Root.DNS

open NR15.Root.Flag
abbrev Control (F : Type) :=
  (Roster.Sheet F × ℕ × ℕ) × (ℤ × ℤ × ℤ) × Mem F × ℕ

def rotor (v : Control F) : Rotor.Input F :=
  (Bundle.delivery v.1.1 v.1.2.1 v.1.2.2,v.2)
def frames (v : Control F) : Torch.Pair F :=
  (Rotor.make (rotor v) false,Rotor.make (rotor v) true)
def wire (v : Control F) := v.1.1.2.1
def charge (v : Control F) :=
  v.1.1.1.1 + Wires.len (wire v).1 + (Wires.plain (wire v)).1.1 +
  (Wires.complete (wire v).1).1.1 + (Wires.outside (wire v)).1 + 1

structure Within (v : Control F) (t : ℝ) : Prop where
  rows : (v.1.1.1.1:ℝ) ≤ t
  span : (Wires.len (wire v).1:ℝ) ≤ t
  plain : ((Wires.plain (wire v)).1.1:ℝ) ≤ t
  outer : ((Wires.outside (wire v)).1:ℝ) ≤ t
  cost : ∀ e, Clipped.cost (Rotor.clipped (rotor v) e) ≤ t

theorem paid_frames {v : ι → Control F} (b : Budget T)
    (h : ∀ i, Within (v i) (T i)) : Paid F v (frames ∘ v) T := by
  have u := (Fixed.var (F:=F)).paid v b
  have d : Paid F v (rotor ∘ v) T :=
    (((u.fst.fst.seq (Roster.paid_board b (fun i => (h i).rows))).pair
      (u.fst.snd.fst.pair ((Fixed.var.fst.snd.snd.asInt).paid v b)))).pair u.snd
  have g (e : Bool) := d.seq (Rotor.paid_make (e:=e) b
    (fun i => (h i).rows) (fun i => (h i).span)
    (fun i => (h i).plain) (fun i => (h i).outer) (fun i => (h i).cost e))
  exact (g false).pair (g true)

end NR15.Flag.Aux.Copper
