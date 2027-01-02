import NR15.Flag.MixFee
import NR15.Flag.MixTwo
/-! Charges for rectangular copies; a pair of widths suffices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {P P' Q Q' R R' : Reg F N} {a b d : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

variable {a₀ b₀ : ι → Shelf} {A₀ A₁ G₀ : ι → Grid F}

def bill (T : ι → ℝ) (a b : ι → Shelf) :=
  ∀ i c, (area (a i) (b i) c:ℝ) ≤ T i

theorem bill.swap (u : bill T a₀ b₀) : bill T b₀ a₀ := by
  intro i c
  have t := u i (!c)
  rw [area,Bool.not_not,mul_comm] at t
  exact t

theorem paid_transcribe (p : Budget T) (q : bill T a₀ b₀) :
    Paid F (fun i => ((a₀ i,b₀ i),A₀ i,G₀ i))
      (fun i => transcribe (a₀ i) (b₀ i) (A₀ i) (G₀ i)) T := by
  have g := (Fixed.var (X:=(Shelf × Shelf) × Grid F × Grid F) (F:=F)).paid
    (fun i => ((a₀ i,b₀ i),A₀ i,G₀ i)) p
  exact (g.fst.pair ((g.snd.fst.pair g.snd.fst).pair g.snd.snd)).seq
    (paid_both (fun i => ((a₀ i,b₀ i),(A₀ i,A₀ i),G₀ i)) p q true)

theorem paid_paint (p : Budget T) (q : bill T a₀ b₀) :
    Paid F (fun i => ((a₀ i,b₀ i),(A₀ i,A₁ i),G₀ i))
      (fun i => paint (a₀ i) (b₀ i) (A₀ i) (A₁ i) (G₀ i)) T :=
  paid_both (fun i => ((a₀ i,b₀ i),(A₀ i,A₁ i),G₀ i)) p q false

end NR15.Flag.Aux.Mix
