import NR15.Flag.QuayStatic
import NR15.Flag.AuxKeep
import NR53.InitLabPeriodBroad

/-! Inputs to one period of dynamic flag maintenance.
N, R and h are fixed upper dimensions and a split threshold.
The number c can be any fixed constant large enough for the
threshold and path bounds. It is independent of the input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F}


abbrev Size := ℕ × ℕ × ℕ
def total (p : Size) := p.1
def rank (p : Size) := p.2.1
def radius (p : Size) := p.2.2
def factor (k N : ℕ) := (k+1)*(logFactor N)^k
def cap (c : ℕ) (p : Size) := radius p * factor c (total p)

structure Sized (c : ℕ) (p : Size) : Prop where
  positive : 0 < rank p
  rows : rank p ≤ total p
  threshold : rank p ≤ (c+1) * (radius p)^2
  charge : (radius p)^2 ≤ (c+1) * rank p

structure Point (c : ℕ) (p : Size) (d : Market.Desk F) (K : Grid F) : Prop
    extends Sized c p where
  dims : d.n ≤ total p
  width : dark d ≤ rank p
  pairs : d.t.pairs ≤ total p
  singles : d.t.rows ≤ rank p
  table : Window.Stored (dep d) K
  short : logFactor (heightSum (world d)+1) ≤ 8*logFactor (total p)
  broad : Bound.Broad d.n (world d)
  depth : tall (total p) (rank p) (radius p) (cap c p) d.n (world d)

def data (p : Size) (d : Market.Desk F) (K : Grid F) := (p,d.t.record d.x,K)

def used (d : Market.Desk F) (J : Selection d.t.pairs) (S : Selection d.t.rows) :=
  (layout d.τ).domain J S

structure Change (d e : Market.Desk F) where
  log : Log
  σ : Fin d.n → Fin e.n
  L : (Fin d.n → F) →ₗ[F] (Fin e.n → F)
  flips : Selection d.t.pairs
  rest : Selection d.t.rows

namespace Change
variable (a : Change d e)

abbrev saved (i : Fin d.n) := survives (world d) a.log i
abbrev hit := used d a.flips a.rest
abbrev held := Set.range (layout d.τ).leg \ a.hit

structure Valid : Prop where
  tight : let x := d.t.read d.x
    Tight d.t.array.matrix (markedCost d.t.charge x.marks) x.dual x.chosen x.live
      (x.chosen ∆ a.flips) a.rest
  retained : Retained (world d) (world e) a.log a.σ a.hit
  serial : ∀ l : Fin d.t.pairs, ∀ b, a.saved ((layout d.τ).leg (l,b)) →
    ∃ j : Fin e.t.pairs, j.val = l.val ∧
      a.σ ((layout d.τ).leg (l,b)) = (layout e.τ).leg (j,b)
  map : ∀ i, a.saved i → a.L (axis F i) = axis F (a.σ i)

def waste (p : Size) := losses (total p) (rank p) (world d) a.log a.hit

end Change
end NR15.Flag.Aux.Epoch

