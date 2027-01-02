import NR15.Cone.Ends
import NR15.Firth.Pay
import NR15.Root.HiProvision
import NR15.Bar.Make
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Firth

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Flag.Renew NR15.Cedar Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g : ℕ} {o : Root.Output} {grid : Grid F}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F} {U : I → Ordinary.Answer}
  {H₁ P₁ R₁ Q₁ K₁ : I → ℕ} {B : I → ℝ}


def fee (δ : ℝ) (N H G Q : ℕ) :=
  max (Press.bill δ H G N) (max (Bar.charge N H 0 : ℝ) (Hull.price δ N H Q))

theorem payline (a : Press.Ready δ t s u H G N D) :
    (Digit.width s:ℝ) ≤ fee δ N H G Q ∧ (Digit.height s:ℝ) ≤ fee δ N H G Q ∧
      (Digit.width s:ℝ)*Digit.height s ≤ fee δ N H G Q := by
  obtain ⟨_,e⟩ := a.setup
  have l : ((Digit.height s+1:ℕ):ℝ)*((Digit.width s+1:ℕ):ℝ) ≤ fee δ N H G Q :=
    (Root.High.Logbook.room_bound e).trans (le_max_left _ _)
  push_cast at l
  have p := Nat.cast_nonneg (α:=ℝ) (Digit.width s)
  have q := Nat.cast_nonneg (α:=ℝ) (Digit.height s)
  have k := mul_nonneg p q
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem grant (a : Press.Ready δ t s u H G N D)
    (e : Bar.PaidRead (Digit.width s) (Digit.height s) N H 0 (Press.base s) s.1.2.2.1.2.1)
    (q : Permit (page t s u) N H Q) :
    Ticket δ (page t s u) N H G Q (fee δ N H G Q) := by
  obtain ⟨j,g⟩ := a.grant
  obtain ⟨i,z⟩ := e.grant
  have l : (Bar.charge N H 0:ℝ) ≤ fee δ N H G Q := le_max_of_le_right (le_max_left _ _)
  have k : Digit.height s ≤ H*H := by
    have b : Digit.height s ≤ 2*t.rows := a.allowed.initial.rows
    have c := a.rank
    omega
  exact ⟨rfl,⟨_,j,g,le_max_left _ _⟩,⟨i,z.read,z.load.trans l,z.parts,z.bill.trans l⟩,
    q,le_max_of_le_right (le_max_right _ _),payline a,
    Cone.ends a.allowed.initial.full (masks t u) a.allowed.changes g k⟩


end NR15.Firth
