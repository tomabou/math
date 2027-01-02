import NR15.Cone.Opened
import NR15.Press.Build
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


theorem limits (a : Press.Ready δ t s u H G N D) :
    Bar.Count (Digit.width s) N 0 (Press.base s) := by
  obtain ⟨w,v,f,_⟩ := a.short
  have q := logFactor_mono v
  refine ⟨f.mass.trans ?_,f.lengths.trans (Nat.mul_le_mul_left _ q)⟩
  simp only [Nat.zero_add,mul_one]
  gcongr

set_option maxHeartbeats 900000 in
theorem prepare (a : Press.Ready δ t s u H G N D) (h : 13*(Digit.width s+1) ≤ N) :
    ∃ b, Opened (Digit.width s) (Digit.height s) b D N H (Press.base s) s.1.2.2.1.2.1 := by
  obtain ⟨m,k,b,e,v,l⟩ := a.height
  have g := a.allowed.initial
  have p := a.rank
  have q := a.size
  have y : Digit.height s ≤ 2*t.rows := g.rows
  have z : Digit.width s ≤ 2*(t.pairs+t.rows) := g.span
  let : NeZero (Digit.width s) := ⟨(Mast.positive g.full t.bounds.2.2.2.1).ne'⟩
  exact ⟨b,Cone.opened g.full rfl g.ordered a.allowed.sums
    ⟨h,show H*H ≤ N by omega,
     show Digit.width s+8*Digit.height s+5 ≤ N by omega,
     show 8*Digit.height s+5 ≤ H*H by omega,by omega⟩ (limits a) v e⟩


end NR15.Firth
