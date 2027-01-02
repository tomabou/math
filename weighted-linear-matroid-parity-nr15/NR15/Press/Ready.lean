import NR15.Press.Invoice
import NR15.Mast.Stature
import NR15.Flag.Turn
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Press

open NR53 NR53.Branched NR53.Branched.Restart NR53.Phys NR53.Phys.Uncut NR53.Ordinary
open NR53.Substitute.Pool NR15.Flag NR15.Flag.Renew Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D w : ℕ}
  {T : ι → Digit.Stage F} {X : ι → Digit.Frame F} {U : ι → Ordinary.Answer}
  {H P R Q : ι → ℕ} {B : ι → ℝ}

def changed (t : Digit.Stage F) (s : Digit.Frame F) (u : Ordinary.Answer) :=
  2*#((t.read s).chosen ∆ chosen t.pairs u.1) + #((t.read s).live \ chosen t.rows u.2)

def base (s : Digit.Frame F) := start (board s) 0

structure Ready (δ : ℝ) (t : Digit.Stage F) (s : Digit.Frame F) (u : Ordinary.Answer)
    (m k n D : ℕ) : Prop where
  allowed : Allowed t s u
  extra : 0 < δ
  rank : 28*t.rows+5 ≤ m*m
  size : 3*(t.pairs+t.rows) + m*m + 4 ≤ n
  changed : m + Press.changed t s u ≤ k
  short : ∃ w ≤ n, Small s w ∧ 165*w*logFactor w ≤ n
  height : ∃ N M h, 0 < N ∧ Aux.tall N M h D (Digit.width s) (base s) ∧ 8*(h+1)+5+D ≤ m

theorem actual (g : Allowed t s u) : moves (page t s u) = changed t s u :=
  (counts g.initial.full g.initial.ordered (masks t u) g.changes).1

theorem Ready.setup (g : Ready δ t s u m k n D) :
    ∃ b, Setup δ (page t s u) m k n b D := by
  obtain ⟨N,M,h,p,q,r⟩ := g.height
  obtain ⟨w,v,f,l⟩ := g.short
  have a := g.allowed
  have i : Digit.height s ≤ 2*t.rows := a.initial.rows
  have j : Digit.width s ≤ 2*(t.pairs+t.rows) := a.initial.span
  have z := g.size
  have b := g.rank
  have c := g.changed
  refine ⟨2*(h+1),⟨by omega,by omega,by omega,g.extra⟩,
    show 14*Digit.height s+5 ≤ m*m by omega,
    show Digit.width s + m*m + t.pairs + t.rows + 4 ≤ n by omega,
    Mast.positive a.initial.full t.bounds.2.2.2.1,?_,f.mass.trans l,
    f.lengths.trans (Nat.mul_le_mul_left _ (logFactor_mono v)),
    Mast.height a.initial.full a.initial.ordered (masks t u) a.changes q p,by omega⟩
  rwa [actual a]


end NR15.Press
