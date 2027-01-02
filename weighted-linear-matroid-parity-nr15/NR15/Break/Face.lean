import NR15.Root.HiBench
import NR15.Domino.Wires
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Break


open NR53 NR53.Front NR53.Phys NR53.Branched NR53.Wedge NR53.Skew
open NR53.Branched.Rescan.Period NR53.Phys.Reader NR15.Flag.Aux NR53.Phys.Bands
open NR15.Tier NR15.Tier.Market NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Flag.Aux.Epoch NR15.Root.High
open Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r k b c : ℕ}
  {d e : Market.Desk F} {t : Digit.Stage F} {s : Digit.Frame F}
  {a : Layout t.pairs (t.read s).live n} {p : Size}
  {u : Log} {out : Table F → Table F} {ok : Table F → Prop}
set_option maxHeartbeats 600000

structure Face (F : Type) [Field F] [DecidableEq F] where
  t : Digit.Stage F
  s : Digit.Frame F
  n : ℕ
  a : Layout t.pairs (t.read s).live n
  C : Matrix (Fin n) (Fin n) F

def data (d : Market.Desk F) : Face F :=
  ⟨d.t,d.x,d.n,layout d.τ,d.C⟩

theorem unique {t' : Digit.Stage F} {s' : Digit.Frame F}
    {a' : Layout t'.pairs (t'.read s').live m}
    (h : t = t') (v : s = s') (y : Digit.width s = n)
    (z : Digit.width s' = m) (r₁ : Names a s.1.2.2.1.2.2)
    (r₂ : Names a' s'.1.2.2.1.2.2) :
    (⟨t,s,n,a,readable n s.1.2.2.1.2.1⟩ : Face F) =
      ⟨t',s',m,a',readable m s'.1.2.2.1.2.1⟩ := by
  subst t' s' n m
  rw [Contact.namesUnique r₁ r₂]

theorem face (d : Market.Desk F) (h : d.t = t) (v : d.x = s) (y : Digit.width s = n)
    (r₁ : Names a s.1.2.2.1.2.2) :
    data d = ⟨t,s,n,a,readable n s.1.2.2.1.2.1⟩ := by
  unfold data
  rw [←Logbook.raw d]
  exact unique h v d.q.filed.length y d.correct.names r₁

abbrev Face.tree (w : Face F) := Branched.start (warehouse w.s) 0
abbrev Face.rank (w : Face F) := Digit.height w.s
abbrev Face.live (w : Face F) := (w.t.read w.s).live


end NR15.Break
