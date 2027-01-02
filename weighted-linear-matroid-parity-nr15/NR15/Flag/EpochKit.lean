import NR15.Flag.EpochFare

/-! Four operations of the flag archive. Numerical values are obtained
from finite code. The hidden change of coordinates and the exchange
witness never occur in the program arguments. -/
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

variable {p : Size} {a : Change d e} {Z : ℕ → Fin d.n → F} {π ρ : Table F}


structure Kit (F : Type) [Field F] [DecidableEq F] where
  X : Type
  k : ℕ
  invariant : Size → Market.Desk F → X → Prop
  credit : Size → Market.Desk F → X → ℝ
  start : Size → Market.Desk F → Grid F → X
  read : Size → Market.Desk F → Grid F → X → ℕ → Mixed.Display F
  drop : Size → {d e : Market.Desk F} → Change d e → Grid F → Grid F → X → Table F
  grow : Size → {d e : Market.Desk F} → Change d e → Grid F → Grid F → X → Table F → X
  probes : Size → {d e : Market.Desk F} → Change d e → Grid F → Grid F → X →
    (ℕ → Fin d.n → F)
  spent : Size → {d e : Market.Desk F} → Change d e → Grid F → Grid F → X → ℝ
  used : Size → {d e : Market.Desk F} → Change d e → Grid F → Grid F → X → Table F → ℝ

variable (b : Kit F)

def describe (p : Size) (d : Market.Desk F) (K : Grid F) (s : b.X) (gate : ℕ) :=
  ∃ w : Market.Hybrid F, Agrees d gate w ∧ w.w = b.read p d K s gate

def ready (c : ℕ) (p : Size) (a : Change d e) (K K' : Grid F) (s : b.X) :=
  Point c p d K ∧ Point c p e K' ∧ a.Valid ∧ b.invariant p d s

def fresh (p : Size) (a : Change d e) (K K' : Grid F) (s : b.X) (ρ : Table F) :=
  Shifted a (b.probes p a K K' s) (b.drop p a K K' s) ρ

def work (p : Size) (a : Change d e) (K K' : Grid F) (s : b.X) (ρ : Table F) :=
  b.spent p a K K' s + b.used p a K K' s ρ

def request (p : Size) (a : Change d e) (K K' : Grid F) (s : b.X) :=
  (data p d K,data p e K',a.log,s)

structure Correct (δ : ℝ) (c : ℕ) : Prop where
  init : ∀ p d K, Point c p d K → b.invariant p d (b.start p d K)
  bounded : ∀ p d s, b.invariant p d s →
    0 ≤ b.credit p d s ∧ b.credit p d s ≤ reserve δ b.k p
  query : ∀ p d K s G, Point c p d K → b.invariant p d s → describe b p d K s G
  remove : ∀ p {d e : Market.Desk F} (a : Change d e) K K' s, ready b c p a K K' s →
    1 ≤ b.spent p a K K' s ∧
    Printed b.k p a (b.probes p a K K' s) (b.drop p a K K' s)
  append : ∀ p {d e : Market.Desk F} (a : Change d e) K K' s ρ, ready b c p a K K' s →
    fresh b p a K K' s ρ →
    1 ≤ b.used p a K K' s ρ ∧
    b.invariant p e (b.grow p a K K' s ρ) ∧
    work b p a K K' s ρ + b.credit p e (b.grow p a K K' s ρ) ≤
      b.credit p d s + charge δ b.k p a

end NR15.Flag.Aux.Epoch

