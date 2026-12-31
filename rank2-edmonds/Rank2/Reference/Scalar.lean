import Rank2.RationalExp.Bits
import Rank2.Normal.Pay
import Rank2.HeightLang.Fraction

/-! Arithmetic expression trees as numerical code. The input is the
ordinary three buffers. Only individual input reads and field operations
occur. No operation on a polynomial is a numerical primitive. -/
set_option autoImplicit false
namespace Rank2.Reference
open Synth Run

variable {n p m L : ℕ} {K : Type} [Field K]

def Charge (a : Data n p m K) (h : K → ℕ) (L : ℕ) : Prop :=
  ∀ {w : ℕ} {y : K}, Fraction (entriesOf a 0) w y → h y ≤ L*w+2

theorem rational (a : Data n p m ℚ) : Charge a bits (inputLength a + 1) :=
  fun h => fraction_bits h

theorem plain (a : Data n p m K) : Charge a (fun _ => 0) 0 :=
  fun _ => Nat.zero_le _

def scalar (n p m : ℕ) : Tm → Code (Data n p m) Scalar
  | .var i => if h : i < size n p m then
      Normal.fetch ((coords n p m).symm ⟨i,h⟩) else .lit false
  | .zero => .lit false
  | .one => .lit true
  | .neg u => .op .sub (.lit false) (scalar n p m u)
  | .add u v => .op .add (scalar n p m u) (scalar n p m v)
  | .mul u v => .op .mul (scalar n p m u) (scalar n p m v)
  | .inv u => .op .div (.lit true) (scalar n p m u)

def cost : Tm → ℕ
  | .var _ => 6
  | .zero | .one => 1
  | .neg u => 1+(cost u+1)
  | .add u v | .mul u v => cost u+(cost v+1)
  | .inv u => 1+(cost u+2)

theorem elementary (t : Tm) :
    Normal.Simple (2+n+p+m) (scalar n p m t) := by
  induction t <;> rw [scalar]
  case var =>
    split
    · exact Normal.fetch_simple _
    · exact .lit _
  all_goals repeat' first | assumption | apply Normal.Simple.op | exact .lit _

theorem fraction (x : ℕ → K) (t : Tm) : Fraction x (cost t) (t.eval x) := by
  induction t with
  | var i => exact (Integral.var x i).fraction.mono (by rw [cost];decide)
  | zero => exact (Integral.zero x).fraction.mono (by decide)
  | one => exact (Integral.one x).fraction.mono (by decide)
  | neg _ h => exact h.neg.mono (by rw [cost];omega)
  | add _ _ h k => exact (h.add k).mono (by rw [cost];omega)
  | mul _ _ h k => exact (h.mul k).mono (by rw [cost];omega)
  | inv _ h => exact h.inv.mono (by rw [cost];omega)

theorem mono {w u : ℕ} (L : ℕ) (h : w ≤ u) : L*w+2 ≤ L*u+2 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

end Rank2.Reference
